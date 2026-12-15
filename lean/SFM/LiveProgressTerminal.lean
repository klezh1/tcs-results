module

public import SFM.LiveProgressModel
public import SFM.LiveProgressSize
public import SFM.PriceTransportThreshold

/-!
# Physical model at its last level

The chosen model lives on the exact signed bank of the current
quotient. The last absolute scale is the center depth.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress LiveProgress.Reset MeasuredSample
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale}
    {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
open InformationCost
variable {k : E.SlotIndex} (D : Design W.current k n (mesh s)) (ρ : Labels (Fin n) (Fin m))

theorem model_radii : (J.model D ρ).radii = Boost.radii J.active.angular := by
  rw [← J.model_center D ρ]
  rfl

theorem model_fields :
    (J.model D ρ).fields = score (D.both J.active) J.active.angular := by
  rw [Model.fields,J.model_center]
  rfl

theorem model_geometry :
    Mesh.Geometry (boosted J.active k (s.p (-14912000))) (J.model D ρ).radii
      (J.model D ρ).fields (2 * Boost.distortion (Fintype.card (Index m)))
      (2 * s.p 64 + 1 + 16) := by
  rw [J.model_radii,J.model_fields]
  exact D.transport J.active

theorem model_fine :
    Mesh.Fine (boosted J.active k (s.p (-14912000))) (J.model D ρ).radii
      (2 * Boost.distortion (Fintype.card (Index m))) (mesh s) := by
  rw [J.model_radii]
  exact D.exact_fine J.active

theorem model_count (h : Large s n) (hm : Fintype.card (Index m) ≤ n+2) :
    Fintype.card (Field m (mesh s)) ≤ (overhead n)^32 := by
  unfold Field
  rw [Fintype.card_sum]
  have ha := h.cardinal hm (Repair.Dyadic.choose s).choose_spec
  change Fintype.card (Core (Index m) (mesh s)) ≤ (overhead n)^6 at ha
  have hi := h.slots hm
  have hb : 2 ≤ overhead n := (show 2 ≤ 2^20 by decide).trans (overhead_min n)
  have hx : 0 < overhead n := by omega
  calc
    _ ≤ (overhead n)^6 + (overhead n)^6 :=
      Nat.add_le_add ha (hi.trans (Nat.pow_le_pow_right hx (by decide)))
    _ = 2 * (overhead n)^6 := (two_mul _).symm
    _ ≤ (overhead n)^7 := by rw [pow_succ' (overhead n) 6]; exact Nat.mul_le_mul_right _ hb
    _ ≤ _ := Nat.pow_le_pow_right hx (by decide)

end
end SFM.CenterUpdate.Host.Epoch.Projection
