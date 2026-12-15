module

public import SFM.PriorPrice

/-!
# Repairing prices from the first watch

The marks are nested through all intervening updates. Consequently
one comparison of the first and current models suffices. All large
instances use a common family of primary maps. At smaller dimensions
every birth label can be exposed.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

open CenterUpdate.Host.Epoch (mesh)
open RestrictionAudit (Setup.Stamp)
variable {X : ι → SetAt n} {A W Y Z : MemoryAt s G ι g} {h : Large s n}

namespace MemoryAt.View

theorem board_changes (D : View X b Y Y) (P : View X b W W)
    (h : Large s n) (he : Y.base.μ = W.base.μ)
    (hz : Y.marks X b ⊆ W.marks X b) :
    (D.board h).Changes (P.board h) P.screen.touch (Repair.jumpCap s) := by
  have hz' : (Y.next X b D.ready).old ⊆ (W.next X b P.ready).old := by
    rwa [← Y.marks_eq X b D.ready,← W.marks_eq X b P.ready]
  have hcommon := D.common P he h
  rcases Y with ⟨⟨μ,_,_,_⟩,_,_,_⟩
  rcases W with ⟨⟨μ',_,_,_⟩,_,_,_⟩
  change μ = μ' at he
  subst μ'
  exact D.projection.changes P.projection (D.design h) (P.design h) g.labels hz'
    D.high P.high hcommon

end MemoryAt.View

namespace Station

variable (R : Station L M π hn t u hu b E f K)

abbrev moment (u : Desk T G ι C) (hu : u.positive) (E : Epoch g ι) (f : File s G ι C g) :=
  f.registers.visit u.data.past.time (u.rows hu) E

include R

theorem reset_view (hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E) :
    MemoryAt.View (target π) b (moment u hu E f) (moment u hu E f) := by
  have hp := R.picture
  rw [R.center.anchor.reset_now hr] at hp
  exact hp

theorem reset_watch (hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E) :
    R.nextFile.registers.watch = some (moment u hu E f) :=
  R.center.anchor.chosen.trans (congrArg some (R.center.anchor.reset_now hr))

theorem discount (p : Price M π h b W) (hw : f.registers.watch = some W) :
    p.base.base.μ = (moment u hu E f).base.μ ∧
      p.base.marks (target π) b ⊆ (moment u hu E f).marks (target π) b := by
  obtain ⟨hgood,he,_,hm⟩ := R.work.ready.previous W hw
  refine ⟨p.same.trans he,p.nested.trans ?_⟩
  have hsub := (moment u hu E f).advance (target π) b W R.center.checked hgood hm
  rwa [← W.marks_eq _ _ hgood, ← MemoryAt.marks_eq _ _ _ R.center.checked] at hsub

end Station
end
end SFM.Prior.Control
