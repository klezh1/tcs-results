module
public import SFM.SparseDesignBudget
public import SFM.SparseSelected
public import SFM.BaseFieldPayment
public import SFM.InternalPriceSparseBooking

/-!
# A funded sparse booking from selected rows

A single offer inequality controls both paid transport and physical
ordering loss. Empty-mass rows incur zero cost. Every other row is
charged against its two local centered widths.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y)
  (j : Entries V κ n) (i : R.Groups j)
  (S : Sparse.Subdivision s b) (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n) (x t : Rows (n^2) → Fin (R.phaseCount j i))
  (phase : Instruction α P.Index → ℝ)
  (hphase : ∀ w, (R.sparseJob P A Y Q j i S hc hs x t w).T.supports phase)

def Winner (w : Rows (n^2)) (o : Ω) :=
  ¬ (∀ v ∈ A.ν.support, R.bills P A Y j i w v = 0) →
    (Y j).offer i w (R.prepared P j i S hc) (Sparse.reference P.layout hs) b
      phase (A.V o).f ((Q j).ticket i w,x w) (t w) ≤
    (12*sparseRate n) * R.rowBudget P A j i w o

theorem booking_funding (h : Large s n) (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16)
    (O : P.OnRows A)
    (hf : Embedding.factor P.Index (Coordinates V κ n d) (Distortion V d) ≤ s.p 1 / 32)
    (hm : ∀ o ∈ A.ν.support, A.B o = R.total P A Y Q o)
    (hw : ∀ o ∈ A.ν.support, ∀ w, R.Winner P A Y Q j i S hc hs x t phase w o) :
    (R.booking P A Y Q j i S hc hs x t phase hphase).Funding ((overhead n:ℝ)^256) := by
  let J := R.sparseJob P A Y Q j i S hc hs x t
  apply Booking.funding _ (fun _ => (b:ℝ)^2) (fun _ => subdivision_square S)
    (fun w => (J w).segment) (fun w => (J w).ordered) (h.cost _ (by decide))
  intro o ho
  refine le_trans (sum_le_sum fun w _ => ?_) (R.budget_scale P A Y Q j i O hf hm he o ho)
  have hn : 0 ≤ R.rowBudget P A j i w o :=
    add_nonneg (width_nn _ _ _ _ (Sparse.oracle_submodular A o) _)
      (width_nn _ _ _ _ (Sparse.oracle_submodular A o) _)
  exact Plan.row_funded i w b phase A (Q j) (R.prepared P j i S hc)
    (Sparse.reference P.layout hs) x t hphase o ho
    (mul_nonneg (mul_nonneg (by norm_num) (sparseRate_nn _)) hn) (hw o ho w)

end
end SFM.LiveProgress.Reset.Design

