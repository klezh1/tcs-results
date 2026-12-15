module

public import SFM.PriorPurchase
public import SFM.CenterUpdateQuiet
public import SFM.RepairAnchor
public import SFM.MeasuredSampleVisitSite

/-!
# Price records at a fixed watch

A renewed calibration goes back to the first installed model of the
epoch. The marks of that model remain marked. A common stored stamp
has one paid rational cost form and a guarantee on every retained
positive row. Both records survive deletion of rows.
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

variable {X : ι → SetAt n} {A W Y Z : MemoryAt s G ι g} {h : Large s n}

namespace MemoryAt.View

def board (P : View X b A W) (h : Large s n) :=
  P.projection.model (P.design h) g.labels

def tariff (P : View X b A W) (D : View X b Y Z) (h : Large s n) :=
  P.projection.priceVisit (P.design h) g.labels (D.board h) P.screen.touch (Repair.jumpCap s)

end MemoryAt.View

structure Price (M : FiniteMenu.Global n) (π : Input n ι) (h : Large s n)
    (b : ℕ) (W : MemoryAt s G ι g) where
  base : MemoryAt s G ι g
  start : MemoryAt.View (target π) b base base
  last : MemoryAt.View (target π) b W W
  same : base.base.μ = W.base.μ
  nested : base.marks (target π) b ⊆ W.marks (target π) b
  bank : Setup.Stamp (Fin n)
  stamp : Setup.Stamp (Fin n)
  form : Kernels.Form (SetAt n)
  listed : form ∈ M.measured

namespace Price

variable (p : Price M π h b W)

abbrev visit := p.last.tariff p.start h

abbrev ticket := p.visit.record p.bank

structure Paid (u : Desk T G ι C) (E : Epoch g ι) : Prop where
  valid : p.visit.Valid
  ready : p.visit.Ready u.paid p.ticket p.stamp
  available : p.form.Supported u.paid
  safe : ∀ i, 0 < u.weight i → E.keep i → p.visit.Good (π.sample i).val p.ticket p.stamp
  exact : ∀ i, 0 < u.weight i → p.form.eval (π.sample i).val = p.stamp.cost (π.sample i).val

variable {p}

theorem Paid.mono (a : p.Paid u E) (hk : ∀ i, E'.keep i → E.keep i) (hl : u.paid ⊆ v.paid)
    (hp : ∀ i, 0 < v.weight i → 0 < u.weight i) : p.Paid v E' :=
  ⟨a.valid,a.ready.mono hl,FiniteMenu.support_mono a.available (fun _ he => hl he),
    fun i hi he => a.safe i (hp i hi) (hk i he),fun i hi => a.exact i (hp i hi)⟩

end Price

def pricePart (T : ℕ) (G : Grid s n) (C : Ground n → Type) (M : FiniteMenu.Global n)
    (π : Input n ι) (h : Large s n) : Part T G ι C where
  paid u b E f := ∀ W, f.registers.watch = some W → ∃ p : Price M π h b W, p.Paid u E
  empty hw _ _ he := by cases hw.symm.trans he
  extend a _ _ _ hw _ hk hl hp := by
    intro W he
    obtain ⟨p,hs⟩ := a W (hw.symm.trans he)
    exact ⟨p,hs.mono hk hl hp⟩

end
end SFM.Prior.Control
