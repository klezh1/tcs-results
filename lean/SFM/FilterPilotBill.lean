module
public import SFM.FilterPilotSegment

/-!
# Charging the pilot design to its comparison variable

The actual ordering potential doubles the first sign and gives the
leading categories weight eight per field. Its grid term is exactly
the mask energy of the comparison. This conversion loses at most
sixteen times the field count.
-/

@[expose] public section
namespace SFM.FilterPilot
open Finset BaseField BaseField.Slots Widths Folds
noncomputable section

private theorem compare {J h x y z p M : ℝ} (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 ≤ p) (hm : 1 ≤ M) :
    J + (8*M*h*(2*x+y) + z) + h*p ≤ 16*M * (J + h*(x+y) + z + h*p) := by
  have ht : 1 ≤ 16*M := by linarith only [hm]
  linarith only [le_mul_of_one_le_left hJ ht,le_mul_of_one_le_left hz ht,
    le_mul_of_one_le_left (mul_nonneg hh hp) ht,
    mul_nonneg (zero_le_one.trans hm) (mul_nonneg hh hy)]

variable {α Z : Type} [Fintype α] [DecidableEq α] [Fintype Z] [Nonempty Z]
  {g q : α → ℝ} {z : Z → α → ℝ} {N m : ℕ} {a δ u h J : ℝ}
  {f : Finset α → ℝ}

theorem weighted_le (hf : IsSubmodular f) (hg : IsBase f g)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (φ : α → ℝ) (t : ℝ × Fin m) :
    J + weighted N (first a δ t.2) u h q z (upperSet (q+φ) t.1) (upperSet (q-φ) t.1) f g +
      h * profile f q φ t.1 ≤
    16 * mult Z * value f g q φ z N a δ u h J t :=
  compare hJ hh (residual_nonneg hg _) (mul_nonneg hu (CountSort.energy_nonneg _ hg))
    (gap_nonneg hf _ _) (mult_ge Z)

end
end SFM.FilterPilot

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

def pilotBill (A : ℕ) (f : Finset α → ℝ) (t : ℝ × Fin (phases d)) :=
  charge (width v) j P.layout.q (Competitor.table P.layout.A f)
    (FilterPilot.price P.layout x f) (pull R.bank (plateau d) (lift P) v)
    (R.base P) (slots d A) (FilterPilot.start v) (spacing v A) (pitch v A) t

theorem pilot_bill (t : ℝ × Fin (phases d)) {f : Finset α → ℝ} (hf : IsSubmodular f) :
    let U := R.pilotScene P v x hA t
    let p := prior P.layout (width v) j
    let l := block P.layout (width v) j
    U.mainWitness.J f p l + U.residual f p l + U.h * U.gap f p l ≤
      16 * Slots.mult (Core V d) * R.pilotBill P v x A f t := by
  have ht := Competitor.table_submodular P.layout.A hf P.members_disjoint
  have hm := SignBase.minor_submodular (labels (width v) j P.layout.q) ht
    (preceding (width v) j P.layout.q)
  have he := FilterPilot.weighted_le
    (q := P.layout.q ∘ labels (width v) j P.layout.q)
    (z := fun i => R.base P i ∘ labels (width v) j P.layout.q)
    (N := slots d A) (a := FilterPilot.start v) (δ := spacing v A)
    hm (price_base P.layout x hf)
    (budget_nn ht (width v) j P.layout.q (R.base P))
    (width_pos v).le (pitch_pos v hA).le
    (pull R.bank (plateau d) (lift P) v ∘ labels (width v) j P.layout.q) t
  dsimp only
  rw [R.pilot_J,Scene.gap,R.pilot_table]
  have hr : (R.pilotScene P v x hA t).residual f (prior P.layout (width v) j)
      (block P.layout (width v) j) =
      Slots.weighted (slots d A) (Slots.first (FilterPilot.start v) (spacing v A) t.2)
        (pitch v A) (width v) (P.layout.q ∘ labels (width v) j P.layout.q)
        (fun i => R.base P i ∘ labels (width v) j P.layout.q)
        (R.pilotScene P v x hA t).F (R.pilotScene P v x hA t).G
        (FilterPilot.localTable (width v) j P.layout.q (Competitor.table P.layout.A f))
        (FilterPilot.price P.layout x f) := by
    rw [← quotient_eq P.layout x]
    rfl
  rw [hr]
  exact he

end
end SFM.LiveProgress.Reset.Design
