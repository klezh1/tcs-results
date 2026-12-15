module

public import SFM.CenterUpdateSliceAtoms
public import SFM.SlabLocalAtomAddress

/-!
# All expanded query addresses agree on a clean local band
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

open Widths

def slicePre (b : ℝ) := (upperSet J.active.layout.q b).biUnion J.active.layout.A

theorem slot_q {x : Fin m} {y : Fin g.size} (hx : g.labels x = .inr y) :
    W.current.q (.inr x) = J.active.layout.q (J.active.atom y) := by
  rw [J.same_angle,hx]
  exact J.active.member_angle (J.active.mem_atom.mpr rfl)

theorem live_q (i : J.active.Index) :
    0 < J.active.layout.q i ∧ J.active.layout.q i < 1 := by
  have hh := (s.positive _).trans_le (J.active.radius_floor i)
  change 0 < min (J.active.layout.q i) (1 - J.active.layout.q i) / 16 at hh
  have ht := (div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 16)).mp hh
  exact ⟨(lt_min_iff.mp ht).1,sub_pos.mp (lt_min_iff.mp ht).2⟩

theorem address (b : ℝ) (U : Finset J.active.Index) (x : Fin m) :
    x ∈ expand g.labels (slicePre J b ∪ U.biUnion J.active.layout.A) ↔
    precedes b (W.current.q (.inr x)) ∨ ∃ i ∈ U, J.destination x = some i := by
  rw [mem_expand]
  cases hx : g.labels x with
  | inl flag =>
    rw [J.same_angle,hx]
    have hd : J.destination x = none := by
      simp [Projection.destination,Projection.label,hx]
    cases flag
    · change false = true ↔ precedes b (W.current.q (.inl false)) ∨ _
      simp [J.pins.1,precedes,hd]
    · change true = true ↔ precedes b (W.current.q (.inl true)) ∨ _
      simp [J.pins.2,precedes]
  | inr y =>
    have hd : J.destination x = some (J.active.atom y) := by
      rw [Projection.destination,Projection.label_iff.mpr hx]; rfl
    have hp := live_q J (J.active.atom y)
    rw [RestrictionAudit.selected,mem_union,slicePre,atomCover,atomCover,mem_upperSet,
      slot_q J hx,hd]
    simp [precedes,hp.1,hp.2.ne]

namespace Clean
variable {J J'} (C : Clean J J' a b)

theorem projection_eq {γ : Type*} [Fintype γ] (ρ : Labels γ (Fin m))
    (U : Finset (Segment J a b)) :
    expand (compose ρ g.labels)
      (slicePre J b ∪ (U.map (inclusion J a b)).biUnion J.active.layout.A) =
    expand (compose ρ g'.labels)
      (slicePre J' b ∪ (U.map (C.localEquiv.toEmbedding.trans
        (inclusion J' a b))).biUnion J'.active.layout.A) := by
  rw [expand_compose,expand_compose]
  apply congrArg (expand ρ)
  ext x
  rw [address,address,C.above]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,hi,hi'⟩
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact ⟨_,mem_map.mpr ⟨j,hj,rfl⟩,(C.destination_iff x j).mp hi'⟩
  · rintro ⟨i,hi,hi'⟩
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact ⟨_,mem_map.mpr ⟨j,hj,rfl⟩,(C.destination_iff x j).mpr hi'⟩

include C in
theorem initial_eq {γ : Type*} [Fintype γ] (ρ : Labels γ (Fin m)) :
    expand (compose ρ g.labels) (slicePre J b) =
    expand (compose ρ g'.labels) (slicePre J' b) := by
  simpa only [map_empty,biUnion_empty,union_empty] using C.projection_eq ρ ∅

end Clean
end
end SFM.LiveProgress.Reset.Projection

