module

public import SFM.RestrictionAudit
public import SFM.SlabReference

/-!
# A slab visit on an actual restricted oracle

Here `α` indexes original elements, `β` the remaining free labels, and
`ι` the atoms in the order. The incumbent is an original address selected
from the paid history. A finite set of threshold and endpoint addresses
suffices for all comparisons required by a visit. The measured width
inequalities are in original coordinates and are invariant under the
normalization offset. An exactness conclusion on the restricted table
therefore certifies the original incumbent.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Slab Interleave
open scoped Classical
noncomputable section

variable {α β ι σ γ : Type*}
  [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq ι]

/-- The physical elements varied by an operation on free labels. -/
def active (ρ : Labels α β) (S : Finset β) := expand ρ S \ expand ρ ∅

omit [Fintype β] in
theorem union_active (ρ : Labels α β) (P S : Finset β) :
    expand ρ P ∪ active ρ S = expand ρ (P ∪ S) := by
  ext i
  simp only [active, mem_union, mem_sdiff, mem_expand]
  cases ρ i <;> simp [selected]

omit [Fintype β] in
theorem mass_table (ρ : Labels α β) (f : Finset α → ℝ) (P S T : Finset β) :
    mass (table ρ f) P S T =
      mass f (expand ρ P) (active ρ S) (active ρ T) := by
  simp only [mass, table, union_active]
  ring

variable (D : Layout β ι σ)

/-- The top threshold matters even if there are no live atoms. -/
def levels : Finset ℝ := insert 1 ((univ.image D.q).filter (0 < ·))

theorem levels_size : (levels D).card ≤ (univ.image D.q).card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_filter_le _ _) _)

theorem threshold {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ∃ a ∈ levels D, D.cut t = D.cut a := by
  let J := (levels D).filter (t ≤ ·)
  have hj : J.Nonempty := ⟨1, mem_filter.mpr ⟨mem_insert_self _ _, hu⟩⟩
  let a := J.min' hj
  obtain ⟨ha, hta⟩ := mem_filter.mp (min'_mem J hj)
  refine ⟨a, ha, ?_⟩
  have eq (i : ι) : (t ≤ D.q i) ↔ (a ≤ D.q i) := by
    refine ⟨fun h => min'_le J _ ?_, fun h => hta.trans h⟩
    exact mem_filter.mpr ⟨mem_insert_of_mem
      (mem_filter.mpr ⟨mem_image_of_mem D.q (mem_univ i), ht.trans_le h⟩), h⟩
  simp only [Layout.cut, eq]

variable [Fintype σ] (ρ : Labels α β)

/-- Addresses needed for comparing the incumbent, excluding width pilots. -/
def needed : Finset (Finset α) :=
  (levels D).image (fun t => expand ρ (D.cut t)) ∪
    univ.image (fun s => expand ρ (D.start s)) ∪
    univ.image (fun s => expand ρ (D.start s ∪ D.region s))

theorem needed_size :
    (needed D ρ).card ≤ (univ.image D.q).card + 1 + 2 * Fintype.card σ := by
  unfold needed
  rw [two_mul, ← add_assoc]
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (levels_size D)) (card_image_le.trans_eq (card_univ))))
    (card_image_le.trans_eq (card_univ)))

theorem threshold_mem {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    expand ρ (D.cut t) ∈ needed D ρ := by
  obtain ⟨u, h, he⟩ := threshold D ht hu
  rw [he]
  exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ h))

theorem start_mem (s : σ) : expand ρ (D.start s) ∈ needed D ρ :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ s)))

theorem end_mem (s : σ) : expand ρ (D.start s ∪ D.region s) ∈ needed D ρ :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ s))

variable [LinearOrder γ] (r : β ↪ γ)

/-- Data about the physical oracle at one retained input. No prices or
claims of optimality on the restricted function are assumed. -/
structure Readings (f : Finset α → ℝ) (X : Finset β) (Z : Finset α)
    (L : σ → ℝ) (h : List (Finset α)) : Prop where
  legal : IsSubmodular f
  minimum : IsMinimizer f (expand ρ X)
  paid : ∀ U ∈ needed D ρ, U ∈ h
  known : Z ∈ h
  best : ∀ U ∈ h, f Z ≤ f U
  widths : ∀ s S T, Cut D.A (D.atoms s) S T →
    mass f (expand ρ (D.start s)) (active ρ S) (active ρ T) ≤ L s

namespace Readings

variable {D ρ} {f : Finset α → ℝ} {X : Finset β} {Z : Finset α} {L : σ → ℝ}
  {h : List (Finset α)} (a : Readings D ρ f X Z L h)

include a in
theorem comparison {S : Finset β} (hs : expand ρ S ∈ needed D ρ) :
    f Z - f (expand ρ ∅) ≤ table ρ f S := by
  rw [table]
  linarith only [a.best _ (a.paid _ hs)]

def visit : Visit D r where
  f := table ρ f
  submodular := submodular ρ a.legal
  normalized := normalized _ _
  b := (exists_lift D.A r (table ρ f) ∅ D.disjoint).choose
  lift := (exists_lift D.A r (table ρ f) ∅ D.disjoint).choose_spec
  X := X
  minimizer := project_minimum ρ a.minimum rfl
  U := f Z - f (expand ρ ∅)
  feasible := by rw [table]; linarith only [a.minimum Z]
  observed _ ht hu := a.comparison (threshold_mem _ _ ht hu)
  endpoints s := ⟨a.comparison (start_mem _ _ s), a.comparison (end_mem _ _ s)⟩
  L := L
  widths s S T hc := by rw [mass_table]; exact a.widths s S T hc

/-- A slab is low precisely when some physical query in the slab could
beat the incumbent. Its threshold is unchanged by renormalization. -/
theorem low_iff (s : σ) :
    s ∈ (a.visit r).low ↔
      ∃ U ⊆ D.region s, f (expand ρ (D.start s ∪ U)) < f Z := by
  rw [Visit.low, mem_filter, and_iff_right (mem_univ s)]
  change SignBase.lower (fun U => table ρ f (D.start s ∪ U)) (D.region s) <
    f Z - f (expand ρ ∅) ↔ _
  constructor
  · intro hlow
    obtain ⟨U, hu, he⟩ := SignBase.exists_lower
      (fun U => table ρ f (D.start s ∪ U)) (D.region s)
    refine ⟨U, hu, ?_⟩
    simp only [table] at he hlow
    linarith only [he, hlow]
  · rintro ⟨U, hu, he⟩
    apply lt_of_le_of_lt (SignBase.lower_le _ hu)
    rw [table]
    linarith only [he]

theorem exact_original (s : Scale ι) {B M : ℝ} (hB : 0 ≤ B)
    (hM : Transport.W s.cost (balanced (a.visit r).g) ≤ M)
    (good : (a.visit r).Retained) (hz : (a.visit r).theta s B M = 0) :
    IsMinimizer f Z :=
  incumbent ρ a.minimum (S := X) rfl ((a.visit r).zero_scale s hB hM good hz).2.2

end Readings
end
end SFM.RestrictionAudit
