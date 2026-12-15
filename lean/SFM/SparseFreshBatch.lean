module
public import SFM.SparseDesignElection

/-!
# The fresh word batch conditional on the stored shifts

A new failure can be charged only if the stored benchmark was met.
When the row is empty the launch bit is false, and neither failure
nor a positive-mass certificate is required.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths
open Kernels FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b) {M : Global n} (hm : M.Sized)
  {proj : Finset P.Index → Addr n} {l : List (Addr n)}
  (E : R.Elections P Y S M proj l)
  (valid : R.Eligible P A Y S M proj l E)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) (o : Ω)

def benchmark (b : ℕ) (e : Fin (R.phaseCount j i)) :=
  (Y j).profileValue i w s (R.fresh P j) (R.both P) (24*n^2*b)
    (Sparse.origin (n^2) (R.height j i)) (meshSize d / b) (R.height j i / b)
    (oracle A o) (R.localBase P A j i w o) e

def Hit (old : R.Word j i) (code : Fin M.letters) :=
  ∀ hp : 0 < R.bills P A Y j i w o,
    Phase.Hit (E j i w).draw
      ((Y j).fresh i w (shifts (R.board P j i S).fresh.phases) (oracle_submodular A o) hp)
      (fun e => R.benchmark P A Y j i w o b (old e)) (6 * R.rowBudget P A j i w o)
      (Plan.cutoff (R.stripTicks j i)) code

include valid in
theorem hit_rate (ho : o ∈ A.ν.support) (old : R.Word j i) :
    (∑ z, (E j i w).draw.codes.law.p z *
      (if ¬ (R.missed P A j i w b o old = 0 → R.Hit P A Y S E j i w o old z)
        then (1:ℝ) else 0)) ≤ error n := by
  have hn : 0 < n := by have := SceneScale.large R.size; omega
  by_cases h : R.missed P A j i w b o old = 0
  · by_cases hp : 0 < R.bills P A Y j i w o
    · let T := Sparse.reference P.layout (le_refl _)
      have hq := (R.sheets.valid j.1).qualified (Y j) i w (oracle_submodular A o)
        (greedy_base _ T.disjoint _ _ w P.layout.q T.all T.nodup (A.V o).submodular)
        (greedy_optimal P.layout.A _ _ w P.layout.q T.all T.sorted _)
        (R.board P j i S) old h hp (E j i w).draw ((valid o ho j i w).law hp)
      refine le_trans ?_ ((Phase.failure _ _ _ _ hq).trans (tail hn))
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
        ((E j i w).draw.codes.law.nonneg z)
      split
      · next hz =>
        rw [ite_eq_left]
        exact fun hh => hz fun _ _ => hh
      · split <;> norm_num
    · have hs (z) : R.Hit P A Y S E j i w o old z := fun hh => False.elim (hp hh)
      simpa only [hs,implies_true,not_true_eq_false,ite_false,mul_zero,sum_const_zero]
        using error_nn n
  · simpa only [h,false_implies,not_true_eq_false,ite_false,mul_zero,sum_const_zero]
      using error_nn n

def freshBatch (a : R.Cell → Fin M.letters) :
    FiniteMenu.Batch n R.Cell Ω M.letters A.ν where
  law x := (E x.1 x.2.1 x.2.2).draw.codes.law
  failure x code u :=
    ¬ (R.missed P A x.1 x.2.1 x.2.2 b u (R.decodedOld P S hm a x) = 0 →
      R.Hit P A Y S E x.1 x.2.1 x.2.2 u (R.decodedOld P S hm a x) code)
  rate x u hu := by
    refine le_trans ?_ (R.hit_rate P A Y S E valid x.1 x.2.1 x.2.2 u hu (R.decodedOld P S hm a x))
    refine sum_le_sum fun _ _ => ?_
    split <;> exact le_rfl

theorem hit {a c : R.Cell → Fin M.letters}
    (ha : ¬ (R.oldBatch P A S hm).bad a o)
    (hc : ¬ (R.freshBatch P A Y S hm E valid a).bad c o) :
    R.Hit P A Y S E j i w o (R.decodedOld P S hm a ⟨j,i,w⟩) (c ⟨j,i,w⟩) :=
  not_not.mp ((R.freshBatch P A Y S hm E valid a).safe hc ⟨j,i,w⟩)
    (R.old_safe P A S hm ha ⟨j,i,w⟩)

end
end SFM.LiveProgress.Reset.Design

