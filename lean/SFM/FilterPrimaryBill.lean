module
public import SFM.FilterPrimarySegment
public import SFM.FilterPilotBill

/-!
# Comparison bound for the augmented pilot

The local greedy price comes from the actual atom scan. Its signed
mesh includes every auxiliary coordinate. The original ramp, now on
the left of the sum type, still pays the two threshold residuals.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths Folds PriceTransport
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d) {j : ℤ}
  (x : Region (width v) j P.layout.q) (hA : 0 < A)

def primaryBill (A : ℕ) (f : Finset α → ℝ) (t : ℝ × Fin (phases d)) :=
  charge (width v) j P.layout.q (Competitor.table P.layout.A f)
    (FilterPilot.price P.layout x f) (pull R.bank (plateau d) (lift P) v)
    (R.both P) (slots d A) (FilterPilot.start v) (spacing v A) (pitch v A) t

def primaryBudget (j : ℤ) (f : Finset α → ℝ) :=
  budget (width v) j P.layout.q (Competitor.table P.layout.A f) (R.both P)

theorem primary_bill (t : ℝ × Fin (phases d)) {f : Finset α → ℝ} (hf : IsSubmodular f) :
    let U := R.primaryScene P v x hA t
    let p := prior P.layout (width v) j
    let l := block P.layout (width v) j
    U.mainWitness.J f p l + U.residual f p l + U.h * U.gap f p l ≤
      16 * Slots.mult (Augmented V d) * R.primaryBill P v x A f t := by
  have ht := Competitor.table_submodular P.layout.A hf P.members_disjoint
  have hm := SignBase.minor_submodular (labels (width v) j P.layout.q) ht
    (preceding (width v) j P.layout.q)
  have he := FilterPilot.weighted_le
    (q := P.layout.q ∘ labels (width v) j P.layout.q)
    (z := fun i => R.both P i ∘ labels (width v) j P.layout.q)
    (N := slots d A) (a := FilterPilot.start v) (δ := spacing v A)
    hm (price_base P.layout x hf)
    (budget_nn ht (width v) j P.layout.q (R.both P))
    (width_pos v).le (pitch_pos v hA).le
    (pull R.bank (plateau d) (lift P) v ∘ labels (width v) j P.layout.q) t
  dsimp only
  rw [R.primary_J,Scene.gap,R.primary_table]
  have hr : (R.primaryScene P v x hA t).residual f (prior P.layout (width v) j)
      (block P.layout (width v) j) =
      Slots.weighted (slots d A) (Slots.first (FilterPilot.start v) (spacing v A) t.2)
        (pitch v A) (width v) (P.layout.q ∘ labels (width v) j P.layout.q)
        (fun i => R.both P i ∘ labels (width v) j P.layout.q)
        (R.primaryScene P v x hA t).F (R.primaryScene P v x hA t).G
        (FilterPilot.localTable (width v) j P.layout.q (Competitor.table P.layout.A f))
        (FilterPilot.price P.layout x f) := by
    rw [← quotient_eq P.layout x]
    rfl
  rw [hr]
  exact he

theorem primary_nn {f : Finset α → ℝ} (hf : IsSubmodular f) :
    0 ≤ R.primaryBudget P v j f :=
  budget_nn (Competitor.table_submodular P.layout.A hf P.members_disjoint) _ _ _ _

include hA in
theorem primary_bill_nn {f : Finset α → ℝ} (hf : IsSubmodular f) (t : ℝ × Fin (phases d)) :
    0 ≤ R.primaryBill P v x A f t :=
  charge_nn (R.primary_batch P v hA) (Competitor.table_submodular P.layout.A hf P.members_disjoint)
    (width_pos v).le (price_base P.layout x hf) _ t

variable {β : Type} [LinearOrder β] {r : α ↪ β}

theorem primary_sum (U : Frame P.layout r (scale P k) Ω) {W : Type} [Fintype W]
    {index : W → ℤ} (hp : Parity index) (o : Ω) :
    (∑ w, R.primaryBudget P v (index w) (U.V o).f) ≤ U.integral (R.both P) o :=
  FilterPilot.total hp (width_pos v)
    (Competitor.table_submodular P.layout.A (U.V o).submodular P.members_disjoint)
    (by simp [Competitor.table,(U.V o).normalized]) _ _

end
end SFM.LiveProgress.Reset.Design
