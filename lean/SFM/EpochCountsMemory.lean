module

public import SFM.EpochCountsBoard

/-!
# Remembering a previous marking visit

The latest marking visit controls the charge for new low bundles.
The last reset controls the retained probability comparison. The two
memories use the same representation and can have different timestamps.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid Ledger Slot decks)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale} {D : Grid s n}

structure MemoryAt (s : Scale) {n : ℕ} (D : Grid s n) (ι : Type) [Fintype ι]
    (g : Ground n) where
  base : Frozen s D ι g
  t : ℕ
  ν : Law ι
  E : Epoch g ι

namespace MemoryAt
variable (A : MemoryAt s D ι g) (X : ι → SetAt n) (b : ℕ)

structure Good : Prop where
  opened : A.base.Open X
  live : A.base.Live X b A.t A.ν A.E.keep

def next (h : A.Good X b) := A.base.mark X b A.t A.ν A.E.keep h.opened h.live

def row (h : A.Good X b) := A.base.row X b A.t A.ν A.E.keep h.opened h.live

def marks := if h : A.Good X b then (A.next X b h).old else ∅

theorem marks_eq (h : A.Good X b) : A.marks X b = (A.next X b h).old :=
  dite_eq_left h

def stack := (EpochCounts.Ground.names g).now (bits X) A.base.μ A.ν D A.base.ledger b A.t

def support (k : D.Radius) := (A.stack X b).support k A.t

abbrev Position (D : Grid s n) (g : Ground n) := Slot D (Index g.size)

def piece (w : Position D g) :=
  (A.stack X b).piece (decks D ((EpochCounts.Ground.names g).first (bits X) A.base.μ))
    A.t w.1 w.2

def prior (X : ι → SetAt n) (b : ℕ) (last : Option (MemoryAt s D ι g)) (w : Position D g) :=
  last.elim ∅ (fun W => W.piece X b w)

def installed (last : Option (MemoryAt s D ι g)) :=
  ∑ w : Position D g with D.radius w.1 ≤ s.p (-960000),
    if A.piece X b w = prior X b last w then (0 : ℝ) else (A.piece X b w).card

def gapAt (i j : Index g.size) :=
  gap A.E.keep (bits X (g.origin i)) (bits X (g.origin j)) A.ν.p

def joint (i j : Index g.size) (o : Bool) :=
  prob A.ν.p (oriented A.E.keep (bits X (g.origin i)) (bits X (g.origin j)) o)

variable (W : MemoryAt s D ι g)

structure Unchanged : Prop where
  marks : W.marks X b = A.marks X b
  high : ∀ k, s.p (-960000) < D.radius k → W.support X b k = A.support X b k
  total : ∀ i j, |A.gapAt X i j - W.gapAt X i j| ≤ s.p (-960000) * W.gapAt X i j
  directed : ∀ i j o, |A.joint X i j o - W.joint X i j o| ≤ s.p (-960000) * W.gapAt X i j

def reset (last : Option (MemoryAt s D ι g)) : Prop :=
  ∀ W, last = some W → ¬A.Unchanged X b W

def refresh (last : Option (MemoryAt s D ι g)) :=
  if A.reset X b last then some A else last

theorem reset_first : A.reset X b none := fun _ h => nomatch h

theorem reset_iff : A.reset X b (some W) ↔ ¬A.Unchanged X b W :=
  ⟨fun h => h W rfl,fun h V he => by cases he; exact h⟩

theorem stays (ha : A.Good X b) (hw : W.Good X b) (h : A.Unchanged X b W) :
    (A.next X b ha).old = (W.next X b hw).old := by
  rw [← A.marks_eq X b ha,← W.marks_eq X b hw,h.marks]

theorem stored (ha : A.Good X b) (hw : W.Good X b) (h : A.Unchanged X b W) :
    (W.row X b hw).visit.Stored (A.row X b ha).visit (s.p (-960000)) :=
  ⟨h.total,h.directed⟩

theorem epoch_eq (ha : A.Good X b) (hw : W.Good X b) (h : W.base.μ = A.base.μ) :
    W.base.epoch X b hw.opened = A.base.epoch X b ha.opened := by
  unfold Frozen.epoch
  congr

end MemoryAt
end
end SFM.Prior.Control
