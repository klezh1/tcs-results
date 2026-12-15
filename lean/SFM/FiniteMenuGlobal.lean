module

public import SFM.FiniteMenuEnlarge
public import SFM.FiniteMenuSlab
public import SFM.MeasuredSampleStock
public import SFM.MeasuredSampleCorners

/-!
# A single menu on the original table

One public natural number bounds the numerical parameters of the finite
constructions. It may be arbitrarily large. The optional extra lists
allow finite dependent catalogues of measurements. Neither oracle values
nor posterior weights occur in the list constructors.

All data on address type Finset (Fin n) are rational affine forms. The
only use of real numbers in defining a plan is to choose among the already
listed operations or their coefficient branches.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels Catalogue
open scoped Classical
noncomputable section

structure Global (n : ℕ) where
  limit : ℕ
  coefficients : Finset ℚ := ∅
  extra : Forms n := ∅
  minors : Minors n := fun _ => ∅

namespace Global
variable {n : ℕ} (P : Global n)

/-- One ceiling for all finite lists and parameter ranges. -/
def bound := max n P.limit + 1

theorem ground_le : n ≤ P.bound := (le_max_left _ _).trans (Nat.le_succ _)

theorem limit_le : P.limit ≤ P.bound := (le_max_right _ _).trans (Nat.le_succ _)

def numbers : Finset ℚ :=
  insert 0 (insert 1 (insert (-1) (P.coefficients ∪ rationals P.bound)))

theorem zero : 0 ∈ P.numbers := mem_insert_self ..

theorem one : 1 ∈ P.numbers := mem_insert_of_mem (mem_insert_self ..)

theorem neg : -1 ∈ P.numbers := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))

theorem coefficient {a : ℚ} (ha : a ∈ P.coefficients) : a ∈ P.numbers :=
  mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ ha)))

theorem number {a : ℚ} (ha : height a ≤ P.bound) : a ∈ P.numbers :=
  mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
    (mem_union_right _ (mem_rationals ha))))

/-- Each canonical dimension has a fixed list of basic local instructions. -/
def fixed (m : ℕ) : Forms m :=
  (MeasuredSample.rectForms (Fin m) ∪
    MeasuredSample.Pilot.pool (Fin m) P.bound P.bound P.bound P.bound) ∪
  (Repair.profileStock (Addr m) (2*P.bound+1) (P.bound+1) ∪
    ForSlab.list (Addr m) m)

def seed : Forms n :=
  ((atoms (Addr n) P.numbers ∪ catalogue (Addr n) P.bound) ∪
    (P.extra ∪ gather P.minors)) ∪
  ((P.fixed n ∪ gather (fun k : Fin (n+1) => P.fixed k.val)) ∪
    Local.universal ∅ n)

/-- Arithmetic stage before variable-length selections. -/
def measured : Forms n := expand P.seed P.numbers P.bound

/-- All aggregate caps and signed terms, including every residual sum. -/
def sums : Forms n := totals (step P.measured P.numbers) P.bound

/-- Further finite arithmetic in an aggregate, e.g. scaling a measured
cap after choosing a dyadic activation. -/
def aggregate : Forms n := expand P.sums P.numbers P.bound

def decisions : Forms n :=
  Trial.menuForms P.aggregate P.numbers P.bound ∪ Local.universal P.aggregate n

/-- Terminal reading and guard tests. None of these signs is used as a
new multiplier on an oracle value. -/
def target : Forms n :=
  MeasuredSample.Guard.forms (grid P.decisions (n ^ 10) (n ^ 202))

abbrev I := ↥P.target
abbrev J := P.I × P.I

def observation : Menu (Addr n) P.I P.J := menu P.target

theorem seed_in : P.seed ⊆ P.measured := subset_expand _ _ _

theorem sums_in : P.sums ⊆ P.aggregate := subset_expand _ _ _

theorem measured_sums : P.measured ⊆ P.sums :=
  (step_subset _ _).trans (subset_totals _ _)

theorem aggregate_decisions : P.aggregate ⊆ P.decisions :=
  (subset_expand _ (Trial.weights P.numbers P.bound) 2).trans subset_union_left

theorem grid_in : grid P.decisions (n^10) (n^202) ⊆ P.target := subset_union_left

theorem decisions_in : P.decisions ⊆ P.target := (subset_grid _ _ _).trans P.grid_in

theorem aggregate_in : P.aggregate ⊆ P.target := P.aggregate_decisions.trans P.decisions_in

theorem measured_in : P.measured ⊆ P.target :=
  P.measured_sums.trans (P.sums_in.trans P.aggregate_in)

theorem entry_in (q : Addr n) : entry q ∈ P.measured :=
  P.seed_in (mem_union_left _ (mem_union_left _
    (mem_union_left _ (entry_mem _ _))))

theorem constant {a : ℚ} (ha : a ∈ P.numbers) : const a ∈ P.measured :=
  P.seed_in (mem_union_left _ (mem_union_left _
    (mem_union_left _ (const_mem ha))))

theorem zero_in : const 0 ∈ P.measured := P.constant P.zero

theorem bounded {a : Form (Addr n)} (ha : size a ≤ P.bound) : a ∈ P.measured :=
  P.seed_in (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_catalogue ha))))

theorem extra_in : P.extra ⊆ P.measured := fun _ ha =>
  P.seed_in (mem_union_left _ (mem_union_right _ (mem_union_left _ ha)))

theorem minors_in : gather P.minors ⊆ P.measured := fun _ ha =>
  P.seed_in (mem_union_left _ (mem_union_right _ (mem_union_right _ ha)))

theorem fixed_in : P.fixed n ⊆ P.measured := fun _ ha =>
  P.seed_in (mem_union_right _ (mem_union_left _ (mem_union_left _ ha)))

theorem fixed_minor (k : Fin (n+1)) :
    projections (Addr n) (P.fixed k.val) ⊆ P.measured := fun _ ha =>
  P.seed_in (mem_union_right _ (mem_union_left _
    (mem_union_right _ (gather_subset (fun j : Fin (n+1) => P.fixed j.val) k ha))))

theorem local_in : Local.universal (∅ : Forms n) n ⊆ P.measured := fun _ ha =>
  P.seed_in (mem_union_right _ (mem_union_right _ ha))

theorem differences_in : differences (Addr n) ⊆ P.measured :=
  subset_union_left.trans P.local_in

theorem family {β : Type} [Fintype β] [DecidableEq β] (hn : Fintype.card β ≤ n) :
    Local.family (Fin n) β ⊆ P.measured :=
  (Local.universal_family hn _).trans P.local_in

theorem slab : ForSlab.list (Addr n) n ⊆ P.target := fun _ ha =>
  P.measured_in (P.fixed_in (mem_union_right _ (mem_union_right _ ha)))

theorem rectangles : MeasuredSample.rectForms (Fin n) ⊆ P.measured :=
  fun _ ha => P.fixed_in (mem_union_left _ (mem_union_left _ ha))

theorem profiles {k m : ℕ} (hk : k ≤ 2*P.bound+1) (hm : m ≤ P.bound+1) :
    Repair.profileStock (Addr n) k m ⊆ P.measured :=
  (profile_subset_of hk hm).trans (fun _ ha =>
    P.fixed_in (mem_union_right _ (mem_union_left _ ha)))

theorem all_grids {F : Forms n} (hf : F ⊆ P.aggregate) :
    grid F (n ^ 10) (n ^ 202) ⊆ P.target :=
  (grid_subset_of (hf.trans P.aggregate_decisions) _ _).trans P.grid_in

theorem guards {F : Forms n} (hf : F ⊆ P.decisions) :
    MeasuredSample.Guard.forms F ⊆ P.target :=
  guard_subset_of (hf.trans (subset_grid _ _ _))

theorem trials {F : Forms n} {C : Finset ℚ} {d : ℕ} (hf : F ⊆ P.aggregate)
    (hc : C ⊆ P.numbers) (hd : d ≤ P.bound) :
    Trial.menuForms F C d ⊆ P.target :=
  (trial_subset_of hf hc hd).trans (subset_union_left.trans P.decisions_in)

theorem primary {N d : ℕ} (hN : N ≤ P.bound) (hd : d ≤ P.bound) :
    Trial.primaryMenu (Addr n) N d ⊆ P.target := by
  apply P.trials _ (empty_subset _) hd
  exact (P.profiles (by omega : 2*N+1 ≤ 2*P.bound+1)
    (Nat.add_le_add_right hN 1)).trans (P.measured_sums.trans P.sums_in)

variable {G : Forms n} {K : Type} [Fintype K]

theorem absolute_menu (hg : G ⊆ P.measured) (hk : Fintype.card K ≤ P.bound) :
    InternalPrice.absoluteMenu G K ⊆ P.target :=
  (absolute_subset_of hg hk P.neg P.zero).trans (P.sums_in.trans P.aggregate_in)

theorem mass_menu {f : K → Form (Addr n)}
    (hf : ∀ i, f i ∈ step P.measured P.numbers) (hk : Fintype.card K ≤ P.bound) :
    masses f ⊆ P.target :=
  (masses_subset hf hk).trans (P.sums_in.trans P.aggregate_in)

theorem exchange (hg : G ⊆ P.measured) (hk : Fintype.card K ≤ n) (u v : K → ↥G) :
    masses (fun i => minus (u i).val (v i).val) ⊆ P.target :=
  P.mass_menu (fun i => minus_mem (hg (u i).property) (hg (v i).property) P.one P.neg)
    (hk.trans P.ground_le)

theorem amounts {f : K → Form (Addr n)} (hf : ∀ i, f i ∈ P.measured)
    (hk : Fintype.card K ≤ P.bound) : masses f ⊆ P.target :=
  P.mass_menu (fun i => step_subset _ _ (hf i)) hk

theorem double {f : Form (Addr n)} (hf : f ∈ P.measured) : f.combine f 1 1 ∈ P.target :=
  P.sums_in.trans P.aggregate_in (subset_totals _ _ (mem_step hf hf P.one P.one))

end Global
end
end SFM.FiniteMenu
