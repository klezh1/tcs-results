module

public import SFM.LiveProgressModel
public import SFM.LiveProgressPersistence
public import SFM.CenterUpdateTouch
public import SFM.RepairModelCost

/-!
# The actual price changes are confined to the charged labels

A surviving label outside the exposure is still a singleton in the
quotient. Its chosen atom leader need not be the label itself, but
the old and the new leaders agree. The stored primary ramps and
unmarked auxiliary values then give equality of each signed field.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection

open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress LiveProgress.Reset MeasuredSample
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale}
    {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)} {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} (J : Projection W g) (J' : Projection Y g')

include J in
theorem present {a : Fin m} (ha : a ∉ W.moved) : ∃ i, g.labels a = .inr i := by
  have hf : (.inr a : Index m) ∉ Z := (W.unexposed W (Subset.refl _) ha).2.2.2
  have he : g.origin (g.labels a) = .inr a :=
    J.single _ hf (by rw [J.naming.low];simp) (by rw [J.naming.high];simp)
      _ (J.same (.inr a))
  cases hv : g.labels a with
  | inl _ => rw [hv] at he; exact (Sum.inr_ne_inl he.symm).elim
  | inr i => exact ⟨i,rfl⟩

theorem route_present {a : Fin m} {i : Fin g.size} (hi : g.labels a = .inr i) :
    (.inr (J.route a) : Index m) = J.active.mark (J.active.atom i) := by
  rw [routes J (i := J.active.atom i) (by simp [destination,label_iff.mpr hi])]
  rfl

theorem same_route (hZ : Z ⊆ Z') {a : Fin m} (ha : a ∉ Y.moved) :
    J.route a = J'.route a := by
  obtain ⟨i,hi⟩ := J.present (LiveProgress.Reset.Projection.earlier hZ ha)
  obtain ⟨i',hi'⟩ := J'.present ha
  apply Sum.inr.inj (α := Bool)
  rw [J.route_present hi,J'.route_present hi']
  exact LiveProgress.Reset.Projection.stable_mark J J' hZ ha hi hi'

variable {k k' : E.SlotIndex} (D : Design W.current k n (mesh s))
    (D' : Design Y.current k' n (mesh s)) (ρ : Labels (Fin n) (Fin m))

theorem changes (hZ : Z ⊆ Z')
    (hk : s.p (-960000) < W.current.G.factor k)
    (hk' : s.p (-960000) < Y.current.G.factor k')
    (hu : s.p 2240064 ≤ Fintype.card (Index m) →
      ∃ v, LiveProgress.Reset.Projection.Uses D v ∧ LiveProgress.Reset.Projection.Uses D' v) :
    (J.model D ρ).Changes (J'.model D' ρ) Y.touch (jumpCap s) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,
    fun _ ha => (W.unexposed Y hZ (Y.off_touch ha).2).1,?_,
    fun _ ha => J.same_route J' hZ (Y.off_touch ha).2,fun i _ => W.step Y hZ i⟩
  intro a ha u
  obtain ⟨hα,hm⟩ := Y.off_touch ha
  obtain ⟨v,hv,hv'⟩ := hu hα
  obtain ⟨i,hi⟩ := J.present (LiveProgress.Reset.Projection.earlier hZ hm)
  obtain ⟨i',hi'⟩ := J'.present hm
  change J.values (D.both _) u a = J'.values (D'.both _) u a
  simp only [values,destination,label_iff.mpr hi,label_iff.mpr hi',Option.map_some,
    Option.elim_some]
  exact LiveProgress.Reset.Projection.signed J J' D D' hZ hm hi hi' hv hv' hk hk' u

end
end SFM.CenterUpdate.Host.Epoch.Projection
