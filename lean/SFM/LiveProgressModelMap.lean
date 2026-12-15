module

public import SFM.CenterUpdateCoordinates
public import SFM.CenterUpdateAnchor
public import SFM.PriceTransportModel
public import SFM.LiveProgressLattice

/-!
# The atom map for the absolute price sampler

Each surviving original label is sent to the atom of its quotient
index. Both pins are omitted. The chosen section uses the current
atom leaders, so priorities use the public ordering of the birth
labels even after pinning and contracting.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress LiveProgress.Reset MeasuredSample
open scoped Classical
noncomputable section

variable {L Ω I : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale}
    {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)

def destination (a : Fin m) : Option J.active.Index :=
  (label g a).map J.active.atom

def delegate : J.active.Index ↪ Fin m :=
  ⟨g.rep ∘ J.active.leader,g.rep_injective.comp J.active.leader_injective⟩

def position (i : J.active.Index) := W.position (J.delegate i)

def route (a : Fin m) := (J.destination a).elim a J.delegate

theorem maps_delegate (i : J.active.Index) : J.destination (J.delegate i) = some i := by
  have ht : label g (J.delegate i) = some (J.active.leader i) :=
    selected g (J.active.leader i)
  simp [destination,ht,J.active.mem_atom.mp (J.active.inside i)]

theorem routes {a : Fin m} {i : J.active.Index} (h : J.destination a = some i) :
    J.route a = J.delegate i := by simp [route,h]

theorem at_position {a : Fin m} {i : J.active.Index} (h : J.destination a = some i) :
    W.position a = J.position i := by
  rw [destination,Option.map_eq_some_iff] at h
  obtain ⟨x,hx,rfl⟩ := h
  exact (J.pos_eq hx).trans (J.member_tick (J.active.mem_atom.mpr rfl))

def values (v : I → J.active.Index → ℝ) (j : I) (a : Fin m) :=
  (J.destination a).elim 0 (v j)

theorem score_collapse (K : ℕ) (v : I → J.active.Index → ℝ) :
    (Scores.ordered K (unit (mesh s)) W.position (J.values v)).Collapse
      (Scores.ordered K (unit (mesh s)) J.position v) (size (mesh s)) J.destination := by
  refine ⟨fun i => ⟨_,J.maps_delegate i⟩,fun _ _ h => J.at_position h,?_,?_,
    fun i => J.interior (J.active.leader i),rfl,rfl⟩
  · rintro a i h (_ | ⟨b,k⟩)
    · simp only [Scores.ordered,Mesh.normalize,Pi.smul_apply,score,Scores.center,J.at_position h]
    cases b <;> simp [Scores.ordered,Mesh.normalize,score,Scores.center,J.at_position h,values,h]
  · intro a h
    change W.position a = 0 ∨ W.position a = size (mesh s)
    cases ha : g.labels a with
    | inl b => cases b <;> simp [J.pin_pos ha]
    | inr i => simp [destination,label,ha] at h

theorem score_lift (K : ℕ) (v : I → J.active.Index → ℝ) (U : Finset J.active.Index) :
    (Scores.ordered K (unit (mesh s)) W.position (J.values v)).lift
      (size (mesh s)) J.destination U = expand g.labels (U.biUnion J.active.layout.A) := by
  ext i
  rw [Scores.mem_lift,mem_expand]
  change W.position i = size (mesh s) ∨ (∃ j ∈ U, J.destination i = some j) ↔ _
  cases hi : g.labels i with
  | inl b =>
    have ht := (size_pos (mesh s)).ne'
    cases b <;> simp [J.pin_pos hi,destination,label,hi,RestrictionAudit.selected,ht.symm]
  | inr j =>
    have hh := label_iff.mpr hi
    have ht := (J.interior j).2.ne
    have hv : ∀ i, j ∈ J.active.layout.A i ↔ J.active.atom j = i :=
      fun _ => J.active.mem_atom
    simp [J.pos_eq hh,ht,destination,hh,RestrictionAudit.selected,hv]

end
end SFM.CenterUpdate.Host.Epoch.Projection
