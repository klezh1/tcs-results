module

public import SFM.CenterUpdateBoard
public import SFM.EpochCountsMemory

/-!
# Replaying an installation from board memory

The reset row and current row use the same birth law. The replay
keeps the stored law, retained event, time, and prior ledger exactly.
Only their proof of membership in the open epoch has to be transported.
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale} {D : Grid s n}
    (A : MemoryAt s D ι g) (X : ι → SetAt n) (b : ℕ)
    (W : MemoryAt s D ι g) (ha : A.Good X b) (hw : W.Good X b)
    (he : W.base.μ = A.base.μ)

include hw he in
def asRow : (A.base.epoch X b ha.opened).Row where
  ν := W.ν
  G := W.E.keep
  t := W.t
  P := W.base.ledger
  valid := hw.live.valid.1
  live := by
    change ((EpochCounts.Ground.names g).now (bits X) A.base.μ W.ν D W.base.ledger b W.t).Live W.t
    rw [← he]
    exact hw.live.live
  mass := hw.live.mass
  half := hw.live.half
  fresh := by
    change ((EpochCounts.Ground.names g).first (bits X) A.base.μ).Fresh _ _
    rw [← he]
    exact hw.live.fresh
  floor := hw.live.floor

theorem watch (h : A.Unchanged X b W) :
    (A.base.epoch X b ha.opened).Watch (A.asRow X b W ha hw he)
      (A.row X b ha) (A.next X b ha).old := by
  refine (A.asRow X b W ha hw he).watch (A.row X b ha) W.base.sheet A.base.sheet
    W.base.old A.base.old (A.base.free_hi X b ha.opened) ha.live.valid.2 ?_ ?_
    (A.stored X b W ha hw h)
  · have hk := (A.stays X b W ha hw h).symm
    rcases A with ⟨⟨μ,ledger,sheet,old⟩,t,ν,E⟩
    rcases W with ⟨⟨μ',ledger',sheet',old'⟩,t',ν',E'⟩
    change μ' = μ at he
    subst μ'
    exact hk
  · intro k hk
    change ((EpochCounts.Ground.names g).now (bits X) A.base.μ W.ν D W.base.ledger b W.t).support
      k W.t = A.support X b k
    rw [← he]
    exact h.high _ hk

variable {R : (A.base.epoch X b ha.opened).Row}
    (w : (A.base.epoch X b ha.opened).Watch R (A.row X b ha) (A.next X b ha).old)

theorem projected (hv : A.E.Valid X A.ν.p) (hs : A.E.Stable X A.ν s) :
    Projection w A.E.live :=
  A.base.projection X b A.t A.ν A.E ha.opened ha.live w hv hs

theorem initial : (A.base.epoch X b ha.opened).Watch
    (A.row X b ha) (A.row X b ha) (A.next X b ha).old :=
  A.base.initial_watch X b A.t A.ν A.E.keep ha.opened ha.live

end
end SFM.Prior.Control.MemoryAt
