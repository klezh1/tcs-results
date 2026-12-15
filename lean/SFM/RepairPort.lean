module

public import SFM.InternalPriceInstallLookup
public import SFM.BaseFieldDesign

/-!
# Using a comparison on a fixed local alphabet

A port embeds the labels of one local block in an ambient atom
layout. It retains the prefix of that block on the ambient ground.
The pilot, including its private tile alphabet, fields, scale and
lottery, is carried through verbatim.
-/

@[expose] public section
namespace SFM.Repair

open Finset BaseField Interleave PriceTransport
open scoped Classical
noncomputable section

structure Port (B α ι : Type) where
  atom : ι → Finset α
  pre : Finset α
  e : B ↪ ι
  r : ι → B
  left : Function.LeftInverse r e

namespace Port

variable {B α ι X : Type} (L : Port B α ι)

def atOne (b : B) : Finset B := {b}

theorem filter_map (l : List B) {f : ι → Bool} {g : B → Bool}
    (he : ∀ i, f (L.e i) = g i) :
    (l.map L.e).filter f = (l.filter g).map L.e := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.filter_cons,List.filter_cons,he,ih]
    split <;> rfl

theorem within_map [DecidableEq X] {tile : B → X} {u v : List B}
    (hw : Path.Within tile u v) :
    Path.Within (tile ∘ L.r) (u.map L.e) (v.map L.e) := by
  intro x
  have hh : ∀ i, ((tile ∘ L.r) (L.e i) == x) = (tile i == x) := by
    intro i
    simp only [Function.comp_apply,L.left i]
  rw [L.filter_map u hh,L.filter_map v hh,hw]

variable [DecidableEq α]

def block (L : Port B α ι) (U : Finset B) := U.biUnion (L.atom ∘ L.e)

def side (L : Port B α ι) (U : Finset B) := L.pre ∪ L.block U

@[simp] theorem block_empty : L.block ∅ = ∅ := by simp [block]

@[simp] theorem side_empty : L.side ∅ = L.pre := by simp [side]

@[simp] theorem block_one (i : B) : L.block {i} = L.atom (L.e i) := by simp [block]

section
variable [DecidableEq B]

@[simp] theorem block_union (U V : Finset B) :
    L.block (U ∪ V) = L.block U ∪ L.block V := by
  simp only [block,union_biUnion]

theorem block_cover (u : List B) :
    L.block (cover atOne u) = cover L.atom (u.map L.e) := by
  induction u with
  | nil => simp [cover]
  | cons i l ih => simp only [cover,List.map_cons,atOne,block_union,block_one,ih]

theorem side_union (U V : Finset B) :
    L.side (U ∪ V) = L.side U ∪ L.block V := by
  rw [side,side,block_union,union_assoc]

theorem side_cover (U : Finset B) (u : List B) :
    L.side (U ∪ cover atOne u) = L.side U ∪ cover L.atom (u.map L.e) := by
  rw [side_union,block_cover]

end

def push (I : Instruction B B) : Instruction α ι where
  pre := L.side I.pre
  old := I.old.map L.e
  newOrder := I.newOrder.map L.e
  X := I.X
  tile := I.tile ∘ L.r
  distance := I.distance
  geometry := I.geometry
  depth := I.depth
  board := I.board
  rational := I.rational
  stable := L.within_map I.stable

theorem phase (I : Instruction B B) (t : ℝ) : (L.push I).phase t ↔ I.phase t :=
  Iff.rfl

omit [DecidableEq α] in
theorem board_mask {T K : Type} [Fintype K] {D : T → T → ℝ} {d b : ℕ}
    (g : Board D K d b) (tile : B → T) (t : ℝ) (k : ℕ) (i : B) :
    (g.pilot (tile ∘ L.r) t).mask k (L.e i) = (g.pilot tile t).mask k i := by
  simp only [Board.pilot]
  by_cases hk : k < Board.total K d b
  · simp only [dite_eq_left hk,Board.atBit,Function.comp_apply,L.left i]
  · simp only [dite_eq_right hk]

theorem pilot_mask (I : Instruction B B) (t : ℝ) (k : ℕ) (i : B) :
    ((L.push I).pilot t).mask k (L.e i) = (I.pilot t).mask k i := by
  exact L.board_mask I.board I.tile t k i

theorem anchor (I : Instruction B B) : (L.push I.anchor).anchor = (L.push I).anchor := by
  have hp := I.anchor_perm.map L.e
  change ((L.push I).reorder (I.anchor.old.map L.e) (I.anchor.newOrder.map L.e)
    (L.within_map I.anchor.stable)).anchor = _
  exact (L.push I).anchor_reorder hp _

end Port
end
end SFM.Repair
