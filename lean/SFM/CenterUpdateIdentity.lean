module

public import SFM.CenterUpdateNested

/-!
# Immutable representative identities at quiet visits

An arbitrary quotient may choose a different representative in a
zero-distance class. For a quiet pair from the controller, equality
of the live grounds forbids this. Equivalent atoms then have literally
equal delegates, priority and physical position. Even a rounding
procedure that breaks ties arbitrarily is safe on that delegate.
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

include hg in
theorem mark_identity (i : J.active.Index) :
    J.active.mark i = J'.active.mark (e₀ i) := by
  subst g'
  have he := J.unique (i := .inr (J.active.leader i))
    (j := .inr (J'.active.leader (atomEquiv J J' hZ hp i))) (raw_atomEquiv J J' hZ hp i)
  exact congrArg g.origin he

include hg in
theorem delegate_identity (i : J.active.Index) :
    J.delegate i = J'.delegate (e₀ i) :=
  Sum.inr.inj (show (.inr (J.delegate i) : Index m) = .inr (J'.delegate (e₀ i)) from
    mark_identity J J' hZ hp hg i)

theorem target_identity (x : Fin m) :
    (J.destination x).map e₀ = J'.destination x := by
  cases h : g.labels x with
  | inl b =>
    have h' := (pinned_same J J' hp x b).mp h
    simp [Projection.destination,Projection.label,h,h']
  | inr i =>
    cases h' : g'.labels x with
    | inl b => cases h.symm.trans ((pinned_same J J' hp x b).mpr h')
    | inr j =>
      simp [Projection.destination,Projection.label,h,h',apply_atomEquiv J J' hZ hp h h']

include hZ hp hg in
theorem route_identity : J.route = J'.route := by
  funext x
  rw [Projection.route,Projection.route,← target_identity J J' hZ hp]
  cases J.destination x with
  | none => rfl
  | some i => exact delegate_identity J J' hZ hp hg i

theorem position_identity (i : J.active.Index) : J.position i = J'.position (e₀ i) := by
  have ht := target_identity J J' hZ hp (J.delegate i)
  rw [J.maps_delegate,Option.map_some] at ht
  exact (congrFun hp (J.delegate i)).trans (J'.at_position ht.symm)

theorem angular_identity (i : J.active.Index) : J.active.angular i = J'.active.angular (e₀ i) := by
  rw [J.angular,J'.angular]
  exact congrArg (fun p : ℕ => (p : ℝ) * Repair.Dyadic.unit (mesh s))
    (position_identity J J' hZ hp i)


end
end SFM.LiveProgress.Reset.Projection
