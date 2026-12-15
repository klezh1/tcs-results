module

public import SFM.CenterUpdateSlice

/-!
# Local equivalence of active atoms in clean bands
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g') {a b : ℝ}

abbrev Segment (a b : ℝ) := {i : J.active.Index // within a b (J.active.angular i)}

def inclusion (a b : ℝ) : Segment J a b ↪ J.active.Index := ⟨Subtype.val,Subtype.val_injective⟩

theorem code_iff (x : Fin m) (i : J.active.Index) :
    routeCode J x = some (J.delegate i) ↔ J.destination x = some i := by
  rw [routeCode,Option.map_eq_some_iff]
  constructor
  · rintro ⟨j,hj,he⟩
    rwa [← J.delegate.injective he]
  · exact fun hi => ⟨i,hi,rfl⟩

namespace Clean
variable {J J'} (C : Clean J J' a b)

include C in
theorem symm : Clean J' J a b where
  same x h := ⟨(C.same x h.symm).1.symm,(C.same x h.symm).2.symm⟩
  above x := (C.above x).symm

include C in
theorem carries (i : Segment J a b) :
    ∃ j : Segment J' a b, J.delegate i = J'.delegate j := by
  obtain ⟨he,hc⟩ := C.same (J.delegate i) (.inl i.property)
  rw [routeCode_delegate,routeCode,eq_comm,Option.map_eq_some_iff] at hc
  obtain ⟨j,hj,hj'⟩ := hc
  refine ⟨⟨j,?_⟩,hj'.symm⟩
  rw [← delegate_q J',hj',← he]
  exact i.property

def localEquiv : Segment J a b ≃ Segment J' a b where
  toFun i := (C.carries i).choose
  invFun j := (C.symm.carries j).choose
  left_inv i := Subtype.ext (J.delegate.injective
    ((C.carries i).choose_spec.trans (C.symm.carries _).choose_spec).symm)
  right_inv j := Subtype.ext (J'.delegate.injective
    ((C.symm.carries j).choose_spec.trans (C.carries _).choose_spec).symm)

theorem delegate_eq (i : Segment J a b) :
    J.delegate i = J'.delegate (C.localEquiv i) := (C.carries i).choose_spec

theorem q_eq (i : Segment J a b) :
    J.active.layout.q i = J'.active.layout.q (C.localEquiv i) := by
  have he := (C.same (J.delegate i) (.inl i.property)).1
  exact he.trans (congrArg (fun x => Y.current.q (.inr x)) (C.delegate_eq i))

theorem destination_iff (x : Fin m) (i : Segment J a b) :
    J.destination x = some i.val ↔ J'.destination x = some (C.localEquiv i).val := by
  rw [← code_iff,← code_iff]
  constructor
  · intro hi
    have hx : within a b (W.current.q (.inr x)) := (code_position J hi).symm ▸ i.property
    rw [← C.delegate_eq,← (C.same x (.inl hx)).2]
    exact hi
  · intro hi
    have hx : within a b (Y.current.q (.inr x)) :=
      (code_position J' hi).symm ▸ (C.localEquiv i).property
    rw [C.delegate_eq,(C.same x (.inr hx)).2]
    exact hi

end Clean
end
end SFM.LiveProgress.Reset.Projection
