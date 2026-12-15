module

public import SFM.RepairPortWire

/-!
# Recovering the ordinal key from an ambient instruction

The physical query table itself may have repeated values. Injectivity
is needed only for the representation of local subsets in the ambient
ground. A leader in each disjoint atom suffices.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField
open scoped Classical
noncomputable section

variable {B α ι : Type} (L : Port B α ι) [DecidableEq α]

theorem side_injective (hd : ∀ i j, i ≠ j → Disjoint (L.atom i) (L.atom j))
    (ha : ∀ i, Disjoint L.pre (L.atom (L.e i)))
    (hn : ∀ i, (L.atom (L.e i)).Nonempty) : Function.Injective L.side := by
  have mem (U : Finset B) (i : B) : i ∈ U ↔ (L.atom (L.e i) ∩ L.side U).Nonempty := by
    constructor
    · intro hi
      obtain ⟨x,hx⟩ := hn i
      exact ⟨x,mem_inter.mpr ⟨hx,mem_union_right _
        (mem_biUnion.mpr ⟨i,hi,hx⟩)⟩⟩
    rintro ⟨x,hx⟩
    obtain ⟨ha',hb⟩ := mem_inter.mp hx
    rcases mem_union.mp hb with hb|hb
    · exact (disjoint_left.mp (ha i) hb ha').elim
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hb
    have he : i = j := by
      by_contra h
      exact disjoint_left.mp (hd _ _ (L.e.injective.ne h)) ha' hxj
    exact he.symm ▸ hj
  intro U V h
  ext i
  rw [mem U,mem V,h]

def retract (J : Instruction α ι) : Instruction B B where
  pre := Function.invFun L.side J.pre
  old := J.old.map L.r
  newOrder := J.old.map L.r
  X := J.X
  tile := J.tile ∘ L.e
  distance := J.distance
  geometry := J.geometry
  depth := J.depth
  board := J.board
  rational := J.rational
  stable := fun _ => rfl

theorem retract_anchor (J : Instruction α ι) :
    (L.retract J.anchor).anchor = (L.retract J).anchor := by
  change ((L.retract J).reorder (J.anchor.old.map L.r) (J.anchor.old.map L.r)
    (fun _ => rfl)).anchor = _
  exact (L.retract J).anchor_reorder (J.anchor_perm.map L.r) _

theorem retract_push (hinj : Function.Injective L.side) (I : Instruction B B) :
    L.retract (L.push I) = I.retarget I.old (fun _ => rfl) := by
  have hl : L.r ∘ L.e = id := funext L.left
  have ht : (I.tile ∘ L.r) ∘ L.e = I.tile := funext fun i => congrArg I.tile (L.left i)
  have hi := Function.leftInverse_invFun hinj I.pre
  simp only [retract,push,hi,List.map_map,hl,List.map_id_fun,ht]
  rfl

theorem retract_key (hinj : Function.Injective L.side) (I : Instruction B B) :
    (L.retract (L.push I).anchor).anchor = I.anchor := by
  rw [L.retract_anchor,L.retract_push hinj]
  rfl

theorem anchor_iff (hinj : Function.Injective L.side) (I J : Instruction B B) :
    (L.push I).anchor = (L.push J).anchor ↔ I.anchor = J.anchor := by
  constructor
  · intro h
    rw [← L.retract_key hinj I,← L.retract_key hinj J,h]
  · intro h
    rw [← L.anchor,← L.anchor J,h]

end
end SFM.Repair.Port

namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Repair.Port
open BaseField.Windows
noncomputable section
variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row}
    {Z : Finset (Index m)} {W : E.Watch R T Z} {g : Ground m}

theorem wire_injective (J : Projection W g) (h : ℝ) (j : ℤ)
    (x : Region h j J.active.layout.q) : Function.Injective (wire J h j x).side :=
  (wire J h j x).side_injective J.active.members_disjoint
    (window_free J.active.layout.A h j J.active.layout.q J.active.order J.active.all
      J.active.order_nodup x J.active.members_disjoint)
    (fun i => ⟨_,J.active.layout.inside ((wire J h j x).e i)⟩)

end
end SFM.LiveProgress.Reset.Projection
