module
public import SFM.SparseCanonAligned

/-! # Transport of installed pilots and scores for matching tickets -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.SameStrip
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Repair Repair.Port BaseField Sparse.Parity
open scoped Classical
noncomputable section
variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m}

abbrev cables (J : Projection W g) (a : ℝ) (z : ℤ)
    (v : BaseField.Windows.Region a z J.active.layout.q) :
    Port (Fin (windowNames J a z).length) (Fin g.size) J.active.Index :=
  Projection.wire J a z v

def normalized {c : ℕ} {α ι : Type} [DecidableEq α]
    (U : Port (Fin c) α ι) (f : Finset α → ℝ) :=
  fun X => f (U.side X) - f (U.side ∅)

def phases {c : ℕ} {α ι : Type} [DecidableEq α]
    (U : Port (Fin c) α ι) (t : Instruction α ι → ℝ) :=
  BaseField.stored t ∘ U.push

def anchors {c : ℕ} {α ι : Type} [DecidableEq α]
    (U : Port (Fin c) α ι) (a : Word c) :=
  a.map fun I => (U.push I).anchor

theorem sub_of_eq {α : Type*} {a b : List α} (h : a = b) : a ⊆ b := by
  subst b
  exact List.Subset.refl _

end
end SFM.LiveProgress.Reset.Projection.SameStrip
