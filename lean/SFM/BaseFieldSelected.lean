module

public import SFM.BaseFieldPrimaryFunding

/-!
# One calibrated primary window

The selected trial, measurements and group design are fixed before a cut
is chosen. Its bound holds simultaneously on all retained worlds.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α]
  (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (U : Frame P.layout r (scale P k) Ω)

structure Selected (w : Window V d) (hA : 0 < A)
    (l : List (Instruction α P.Index)) (τ : Instruction α P.Index → ℝ) where
  Z : R.offerAt P U w
  x : Region (width w.1) w.2 P.layout.q
  phase : Fin (phases d)
  T : (R.primaryScene P w.1 x hA (Z.y,phase)).Design (block P.layout (width w.1) w.2)
  built : T.Built (R.primaryScene P w.1 x hA (Z.y,phase)).mainWitness
    (prior P.layout (width w.1) w.2)
  acts : T.acts ⊆ l
  price : ∀ o ∈ U.ν.support,
    (1:ℝ)/2^Z.depth * (T.M (U.V o).f (prior P.layout (width w.1) w.2) τ +
      T.L (U.V o).f τ / (A:ℝ)^2) ≤
    8 * sparseRate n * R.primaryBudget P w.1 w.2 (U.V o).f

end
end SFM.LiveProgress.Reset.Design
