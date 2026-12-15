module

public import SFM.InternalPricePrimaryInstall
public import SFM.FilterPrimaryAlign
public import SFM.InternalPriceCanonical
public import SFM.RestrictionAuditPrePower
public import SFM.BaseFieldRecord

/-!
# Activated primary bookings on a common trial record

The predecessor is the intersection preceding the two signed bands.
An activated physical window therefore has exactly the charged prefix
and the activation exponent selected by the trial.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths InternalPrice InformationCost FiniteMenu
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (U : Frame P.layout r (scale P k) Ω)
  (w : W → Window V d) (Z : ∀ a, R.offerAt P U (w a))
  (x : ∀ a, Region (width (w a).1) (w a).2 P.layout.q)
  (hA : 0 < A) (phase : W → Fin (phases d))
  (T : ∀ a, (R.scenes P U w Z x hA phase a).Design (block P.layout (width (w a).1) (w a).2))

def primary_booking
    (ht : ∀ a, (T a).Built (R.scenes P U w Z x hA phase a).mainWitness
      (prior P.layout (width (w a).1) (w a).2))
    (τ : Instruction α P.Index → ℝ) (hτ : ∀ a, (T a).supports τ) :
    Booking T ((R.field P U w Z).windows U)
      (fun a => prior P.layout (width (w a).1) (w a).2) s where
  atom _ := rfl
  score a := R.primary_center P (w a).1 (x a) hA ((Z a).y,phase a)
  predecessor := R.primary_before P U w Z x hA phase
  probability _ := (one_div_le_one_div_of_le one_pos (one_le_pow₀ one_le_two)).trans_eq one_div_one
  phase := τ
  support := hτ
  executable a := (ht a).executable
  K := PriceTransport.passes n (Sparse.SceneScale.depth n)
  passes _ := le_rfl
  d := Sparse.SceneScale.floor s
  floor := s.mono (show (-32000321:ℤ) ≤ -32000320 by decide)
  distance _ := le_rfl

theorem primary_listed {M : Global n} (hM : M.Sized) (a : W) :
    Listed M.numbers (((R.field P U w Z).windows U).prob a) :=
  hM.primary_activation ((show 2 ≤ 32 by decide).trans (Sparse.SceneScale.large R.size))
    (R.field_exponent P U w Z a)

end
end SFM.LiveProgress.Reset.Design
