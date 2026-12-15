module

public import SFM.InternalPriceSparsePatch
public import SFM.EpochCountsMaskCount

/-! # Sparse comparison schedules supported by a prescribed row set -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InformationCost InternalPrice
open FiniteMenu FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n)
  (x : R.Samples P Y) (old : R.Phases)

abbrev Marks := ∀ (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)),
    Fin (repeats n) → Fin (repeats n) → Finset (Fin (R.rowLabels P j i w).length)

def rowSupport (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) :=
  localSet (Sparse.activeSet (H.G.outside j.1) (lift P)) P.layout.q (R.height j i) i.2 w

variable (fresh : R.FreshRows) (χ : R.Marks P)

structure PatchLoads (C : ℝ) : Prop where
  positive : ∀ j i w, fresh j i w → (R.rowSupport P j i w).Nonempty
  total : ∀ j i, ((∑ w ∈ univ.filter (fresh j i), (R.rowSupport P j i w).card : ℕ):ℝ) ≤ C

def MarkCount (t : ℕ) :=
  ∀ j i w, fresh j i w → ∀ a z, (χ j i w a z).card ≤
    (R.rowSupport P j i w).card + (3*(2*t+1)+2)

def patchAction (c : R.Ballot) (w : Rows (n^2)) :=
  if fresh c.1 c.2.1 w then
    R.patchActs P Y S hc hs x old c.1 c.2.1 w c.2.2.1 c.2.2.2
      (χ c.1 c.2.1 w c.2.2.1 c.2.2.2)
  else []

def patchPool := Install.pool fun c : R.Ballot =>
  Install.pool (R.patchAction P Y S hc hs x old fresh χ c)

theorem patchPool_mem (j : Entries V κ n) (i : R.Groups j)
    (w : Rows (n^2)) (hw : fresh j i w) (a z : Fin (repeats n)) :
    R.patchActs P Y S hc hs x old j i w a z (χ j i w a z) ⊆
      R.patchPool P Y S hc hs x old fresh χ := by
  intro I hI
  refine (Install.member I).mpr ⟨⟨j,i,a,z⟩,(Install.member I).mpr ⟨w,?_⟩⟩
  simpa only [patchAction,ite_eq_left hw] using hI

omit [DecidableEq V] in
private theorem sub_pool {I A B : Type} [Fintype I]
    (a b : I → List (Instruction A B)) (h : ∀ i, (a i).Sublist (b i)) :
    (Install.pool a).Sublist (Install.pool b) := by
  unfold Install.pool
  induction (univ : Finset I).toList with
  | nil => exact List.Sublist.refl _
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h i).append ih

theorem patchPool_sub :
    (R.patchPool P Y S hc hs x old fresh χ).Sublist (R.trialPool P Y S hc hs x old) := by
  refine sub_pool _ _ fun c => sub_pool _ _ fun w => ?_
  rw [patchAction]
  split
  · exact R.patchActs_sub P Y S hc hs x old c.1 c.2.1 w c.2.2.1 c.2.2.2 _
  · exact List.nil_sublist _

theorem patchPool_cost_eq :
    Schedule.cost (R.patchPool P Y S hc hs x old fresh χ) n =
      ∑ c : R.Ballot, ∑ w ∈ univ.filter (fresh c.1 c.2.1),
        Schedule.cost (R.patchActs P Y S hc hs x old c.1 c.2.1 w c.2.2.1 c.2.2.2
          (χ c.1 c.2.1 w c.2.2.1 c.2.2.2)) n := by
  rw [patchPool,Install.cost_pool]
  refine sum_congr rfl fun c _ => ?_
  rw [Install.cost_pool,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  rw [patchAction]
  split <;> rfl

end
end SFM.LiveProgress.Reset.Design
