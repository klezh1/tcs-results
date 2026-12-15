module

public import SFM.LiveProgressModelMap
public import SFM.LiveProgressFine

/-!
# The price model on the physical table

The transport model is built from the public quotient and its active
atoms. It uses the same signed fields and the same rounded mesh as
the measured local frame. Its physical images agree with the expansion
of those atoms into the original caller's labels.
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

abbrev Field (m d : ℕ) := Core (Index m) d ⊕ Sparse.Slot (Fintype.card (Index m))

variable {k : E.SlotIndex} (D : Design W.current k n (mesh s)) (ρ : Labels (Fin n) (Fin m))

theorem at_bound (x : Fin m) : 0 ≤ Scores.center (unit (mesh s)) W.position x ∧
    Scores.center (unit (mesh s)) W.position x ≤ 1 := by
  simpa only [Scores.center,W.physical] using W.current.q_range (.inr x)

theorem values_bound (a : Field m (mesh s)) (x : Fin m) :
    |J.values (D.both J.active) a x| ≤ 1 := by
  unfold values
  cases J.destination x with
  | none => exact (abs_zero (α := ℝ)).le.trans zero_le_one
  | some i => exact D.bounded J.active a i

def model : PriceTransport.Model (Fin m) (Fin n) ℕ J.active.Index (Field m (mesh s)) where
  step := unit (mesh s)
  pos := unit_pos _
  top := size (mesh s)
  old := W.position
  now := J.position
  birth := J.values (D.both J.active)
  live := D.both J.active
  priority := J.naming.embedding
  pick := J.delegate
  index := J.destination
  resolve := J.route
  section_eq := J.maps_delegate
  resolve_eq := fun _ _ h => J.routes h
  proj := expand ρ
  sub := submodular ρ
  radius i := radius (Tie.tick (unit (mesh s)) i)
  collapse i := J.score_collapse _ _
  old_balanced i := Scores.ordered_balanced (by positivity) (unit_pos _).le
    (score.range (at_bound (W := W)) (J.values_bound D))
  balanced i := Scores.ordered_balanced (by positivity) (unit_pos _).le
    (score.range (fun i => at_bound (W := W) (J.delegate i)) (D.bounded J.active))

theorem model_center : (J.model D ρ).center = J.active.angular := J.angular.symm

theorem model_images (U : Finset J.active.Index) :
    (J.model D ρ).images U = expand (compose ρ g.labels) (U.biUnion J.active.layout.A) := by
  change expand ρ ((Scores.ordered (2^0) (unit (mesh s)) W.position
    (J.values (D.both J.active))).lift (size (mesh s)) J.destination U) = _
  rw [J.score_lift,expand_compose]

theorem model_table (f : Table (Fin n)) (U : Finset J.active.Index) :
    (J.model D ρ).table f U =
      RestrictionAudit.table (compose ρ g.labels) f (U.biUnion J.active.layout.A) := by
  change f ((J.model D ρ).images U) - f ((J.model D ρ).images ∅) = _
  rw [J.model_images,J.model_images,biUnion_empty,RestrictionAudit.table]

end
end SFM.CenterUpdate.Host.Epoch.Projection
