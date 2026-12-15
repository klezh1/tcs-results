module

public import SFM.CenterUpdateSliceAddress
public import SFM.RepairPort

/-!
# Local ports for the physical comparison ledger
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

open Repair

def slicePort {B : Type} [Nonempty B] (e : B ↪ Segment J a b) :
    Port B (Fin g.size) J.active.Index where
  atom := J.active.layout.A
  pre := slicePre J b
  e := e.trans (inclusion J a b)
  r := Function.invFun (e.trans (inclusion J a b))
  left := Function.leftInverse_invFun (e.trans (inclusion J a b)).injective

theorem sliceSide {B : Type} [Nonempty B] (e : B ↪ Segment J a b) (U : Finset B) :
    (slicePort J e).side U =
      slicePre J b ∪ ((U.map e).map (inclusion J a b)).biUnion J.active.layout.A := by
  apply congrArg (slicePre J b ∪ ·)
  ext x
  rw [Port.block,mem_biUnion,Finset.map_map,mem_biUnion]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact ⟨_,mem_map.mpr ⟨i,hi,rfl⟩,hx⟩
  · rintro ⟨j,hj,hx⟩
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact ⟨i,hi,hx⟩

namespace Clean
variable {J J'} (C : Clean J J' a b)

theorem mark_eq (i : Segment J a b) :
    J.active.mark i = J'.active.mark (C.localEquiv i) :=
  congrArg Sum.inr (C.delegate_eq i)

theorem port_eq {γ : Type*} [Fintype γ] (ρ : Labels γ (Fin m))
    {B : Type} [Nonempty B] (e : B ↪ Segment J a b) (U : Finset B) :
    expand (compose ρ g.labels) ((slicePort J e).side U) =
    expand (compose ρ g'.labels) ((slicePort J' (e.trans C.localEquiv.toEmbedding)).side U) := by
  rw [sliceSide,sliceSide,C.projection_eq ρ (U.map e),Finset.map_map,Finset.map_map]
  rfl

theorem port_q {B : Type} [Nonempty B] (e : B ↪ Segment J a b) (i : B) :
    J.active.layout.q ((slicePort J e).e i) =
    J'.active.layout.q ((slicePort J' (e.trans C.localEquiv.toEmbedding)).e i) :=
  C.q_eq (e i)

theorem port_mark {B : Type} [Nonempty B] (e : B ↪ Segment J a b) (i : B) :
    J.active.mark ((slicePort J e).e i) =
    J'.active.mark ((slicePort J' (e.trans C.localEquiv.toEmbedding)).e i) :=
  C.mark_eq (e i)

end Clean
end
end SFM.LiveProgress.Reset.Projection
