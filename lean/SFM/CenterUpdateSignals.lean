module

public import SFM.CenterUpdateIdentity

/-!
# Identical fields and physical values when a reset is reused
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (hZ : Z = Z') (hp : W.position = Y.position) (hg : g = g')

local notation "e₀" => atomEquiv J J' hZ hp

variable {k k' : E.SlotIndex} {d : ℕ}
    (D : Design W.current k n d) (D' : Design Y.current k' n d)
    (hb : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i) (ha : D.aux = D'.aux)

set_option maxHeartbeats 85000
include hg hb ha in
theorem field_identity (x : Core (Index m) d ⊕ Sparse.Slot (Fintype.card (Index m))) (i : J.active.Index) :
    D.both J.active x i = D'.both J'.active x (e₀ i) := by
  rcases x with (_ | ⟨j,z⟩) | x
  · exact congrArg (· / 16) (angular_identity J J' hZ hp i)
  · exact congrArg (BaseField.roundRamp (plateau d) (Repair.Dyadic.unit d) j.val)
      ((hb j z (J.active.mark i)).trans
        (congrArg ((D'.bank j).raw z) (mark_identity J J' hZ hp hg i)))
  · exact (congrFun (congrFun ha x) (J.active.mark i)).trans
      (congrArg (D'.aux x) (mark_identity J J' hZ hp hg i))

end
end SFM.LiveProgress.Reset.Projection
