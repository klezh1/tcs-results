module

public import SFM.RepairPortOrdinal
public import SFM.RepairPortLookup

/-!
# Physical pilot transfer under local agreement

A word on the ordered window is a list of pilots on its ordinal labels.
Its phase funding survives every change to the rest of the contraction,
every extension of the query history and every restriction of the rows.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField FiniteMenu.Catalogue InternalPrice.Install RestrictionAudit
open scoped Classical
noncomputable section

abbrev Word (k : ℕ) := List (Instruction (Fin k) (Fin k))

def castWord {k k' : ℕ} (he : k = k') (a : Word k) : Word k' := he ▸ a

theorem castWord_congr {X : Type*} (k : X → ℕ) (a : ∀ x, Word (k x)) {x y : X}
    (hx : x = y) (he : k x = k y) : castWord he (a x) = a y := by
  subst y
  rfl

theorem transfer_word {n k k' : ℕ} {α α' ι ι' Ω : Type}
    [DecidableEq α] [DecidableEq α']
    {f : Ω → Addr n → ℝ} {ρ : Labels (Fin n) α} {ρ' : Labels (Fin n) α'}
    {paid paid' : List (Addr n)} {S S' : Finset Ω}
    {oldpool : List (Instruction α ι)}
    (L : Port (Fin k) α ι) (L' : Port (Fin k') α' ι')
    (a : Word k) (a' : Word k') (he : k = k') (has : castWord he a = a')
    (hp : ∀ U, RestrictionAudit.expand ρ (L.side U) = RestrictionAudit.expand ρ' (L'.side (U.map (finCongr he).toEmbedding)))
    (hL : a.map (fun I => (L.push I).anchor) ⊆ oldpool)
    (hh : paid ⊆ paid') (hs : S' ⊆ S)
    (hok : Funded L.atom (RestrictionAudit.expand ρ) oldpool paid S (fun o => table ρ (f o))) :
    Funded L'.atom (RestrictionAudit.expand ρ') (a'.map (fun I => (L'.push I).anchor))
      paid' S' (fun o => table ρ' (f o)) := by
  subst k'
  change a = a' at has
  subst a'
  have he' (U) : RestrictionAudit.expand ρ (L.side U) = RestrictionAudit.expand ρ' (L'.side U) := by
    simpa only [finCongr_refl,Equiv.refl_toEmbedding,map_refl] using hp U
  rw [show a.map (fun I => (L'.push I).anchor) =
    (a.map L'.push).map Instruction.anchor by rw [List.map_map]; rfl]
  refine L.transfer L' a ?_ he' ?_ hh (hok.restrict (List.Subset.refl _) (List.Subset.refl _) hs)
  · rw [List.map_map]
    exact hL
  · intro o _ U
    simp only [table,sub_sub_sub_cancel_right,he']

end
end SFM.Repair.Port

namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Repair Repair.Port BaseField BaseField.Windows FiniteMenu.Catalogue InternalPrice.Install
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    (h : ℝ) (j : ℤ)

theorem wire_side (J : Projection W g) (x : Region h j J.active.layout.q)
    (U : Finset (Fin (windowNames J h j).length)) :
    (wire J h j x).side U =
      slicePre J (BaseField.Windows.hi h j + h/4) ∪ (((U.map (windowIso J h j).toEmbedding).map
        (inclusion J (BaseField.Windows.lo h j - h/4) (BaseField.Windows.hi h j + h/4)))).biUnion J.active.layout.A := by
  apply congrArg (slicePre J (BaseField.Windows.hi h j + h/4) ∪ ·)
  ext t
  rw [Port.block,mem_biUnion,Finset.map_map,mem_biUnion]
  constructor
  · rintro ⟨i,hi,ht⟩
    exact ⟨_,mem_map.mpr ⟨i,hi,rfl⟩,ht⟩
  · rintro ⟨i,hi,ht⟩
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
    exact ⟨k,hk,ht⟩

namespace Clean
variable (C : Clean J J' (BaseField.Windows.lo h j - h/4) (BaseField.Windows.hi h j + h/4)) (ρ : Labels (Fin n) (Fin m))
  (x : Region h j J.active.layout.q) (x' : Region h j J'.active.layout.q)

include C

theorem address (U : Finset (Fin (windowNames J h j).length)) :
    RestrictionAudit.expand (compose ρ g.labels) ((wire J h j x).side U) =
      RestrictionAudit.expand (compose ρ g'.labels) ((wire J' h j x').side
        (U.map (finCongr (C.window_size h j)).toEmbedding)) := by
  have he :
      (windowIso J h j).toEmbedding.trans
        (C.localEquiv.toEmbedding.trans (inclusion J' (BaseField.Windows.lo h j - h/4) (BaseField.Windows.hi h j + h/4))) =
      (finCongr (C.window_size h j)).toEmbedding.trans
        ((windowIso J' h j).toEmbedding.trans (inclusion J' (BaseField.Windows.lo h j - h/4) (BaseField.Windows.hi h j + h/4))) := by
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val (C.ordinal h j i)
  rw [wire_side,wire_side,C.projection_eq ρ,Finset.map_map,Finset.map_map,
    Finset.map_map,he]

theorem transferred {f : Ω → Addr n → ℝ} {paid paid' : List (Addr n)} {S S' : Finset Ω}
    {oldpool : List (Instruction (Fin g.size) J.active.Index)}
    (a : Word (windowNames J h j).length) (a' : Word (windowNames J' h j).length)
    (has : castWord (C.window_size h j) a = a')
    (hL : a.map (fun I => ((wire J h j x).push I).anchor) ⊆ oldpool)
    (hh : paid ⊆ paid') (hs : S' ⊆ S)
    (hok : Funded J.active.layout.A (RestrictionAudit.expand (compose ρ g.labels)) oldpool paid S
      (fun o => table (compose ρ g.labels) (f o))) :
    Funded J'.active.layout.A (RestrictionAudit.expand (compose ρ g'.labels))
      (a'.map (fun I => ((wire J' h j x').push I).anchor)) paid' S'
      (fun o => table (compose ρ g'.labels) (f o)) :=
  transfer_word (wire J h j x) (wire J' h j x') a a' (C.window_size h j) has
    (C.address h j ρ x x') hL hh hs hok

end Clean
end
end SFM.LiveProgress.Reset.Projection
