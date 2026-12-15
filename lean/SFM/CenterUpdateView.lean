module

public import SFM.CenterUpdateRaw
public import SFM.LiveProgressSize
public import SFM.PriorStation

/-!
# The entire installed measurement geometry at a public station

A view uses two existing register values, the latest readout and the
last reset. No belief or hidden test has to be recovered from a cache.
The same definitions can be used on a current station and on the most
recent pair of registers for which the physical addresses were paid.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n} {X : ι → SetAt n} {b : ℕ}

namespace MemoryAt

structure View (X : ι → SetAt n) (b : ℕ) (A W : MemoryAt s G ι g) : Prop where
  ready : A.Good X b
  old : W.Good X b
  same : W.base.μ = A.base.μ
  quiet : A.Unchanged X b W
  count : ((A.next X b ready).old.card : ℝ) ≤ s.p 2240000
  valid : A.E.Valid X A.ν.p
  stable : A.E.Stable X A.ν s

namespace View

variable {A W : MemoryAt s G ι g} (P : View X b A W) (h : Large s n)

def birth := A.base.epoch X b P.ready.opened

theorem screen : P.birth.Watch (A.asRow X b W P.ready P.old P.same)
    (A.row X b P.ready) (A.next X b P.ready).old :=
  A.watch X b W P.ready P.old P.same P.quiet

theorem projection : Projection P.screen A.E.live :=
  A.projected X b P.ready P.screen P.valid P.stable

theorem identity :
    ∀ i ∉ (A.next X b P.ready).old,
      (A.asRow X b W P.ready P.old P.same).visit.rep P.birth.order i = i :=
  MemoryAt.rep_identity P.quiet

def palette (h : Large s n) :=
  P.birth.palette (h.room P.birth.card (Repair.Dyadic.choose s).choose_spec)

def design (h : Large s n) :
    Reset.Design P.screen.current P.birth.slot n (mesh s) :=
  P.screen.installed (P.palette h) P.count P.identity

theorem high : s.p (-960000) < P.screen.current.G.factor P.birth.slot := P.screen.high_slot.1

theorem flat : Reset.Projection.HighFlat (P.design h) := P.screen.flat _ _ _

theorem active (k : Position G g) : (P.screen.current.G.outside k)ᶜ = A.piece X b k :=
  P.screen.on_bundle k

end View
end MemoryAt

namespace Station
variable {t : ℕ} {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {E : Epoch g ι} {f : File s G ι C g}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K)

theorem picture : MemoryAt.View (target π) b
    (f.registers.visit u.data.past.time (u.rows hu) E) R.center.anchor.old :=
  ⟨R.center.checked,R.center.anchor.good,R.center.anchor.same,R.center.anchor.unchanged,
    ((f.registers.visit _ _ _).marks_eq (target π) b R.center.checked) ▸ R.marks,
    R.center.valid,R.center.stable⟩

def design (h : Large s n) :
    Reset.Design R.center.anchor.screen.current R.center.birth.slot n (mesh s) :=
  R.picture.design h

end Station
end
end SFM.Prior.Control
