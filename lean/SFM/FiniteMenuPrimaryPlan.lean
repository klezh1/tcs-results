module

public import SFM.FiniteMenuLedgerPart
public import SFM.FiniteMenuPortablePrimary
public import SFM.InternalPricePrimaryInvoice

/-!
# Primary comparison work for a single front reply

The changing cells are paid from the current allowance. Every other
cell required on this reply already has a portable permit.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress.Reset LiveProgress.Reset.Projection
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
variable (h : Large s n) (π : Input n ι) (M : FiniteMenu.Global n)
    (u : Desk T G ι C) (b : ℕ) (E : Epoch g ι) (f : File s G ι C g)

def File.PrimaryHistory :=
  ∀ W A, f.registers.watch = some W → f.registers.latest = some A →
    ∃ P : MemoryAt.View (target π) b A W, ∀ w,
      PortablePrimary P.projection (P.design h) M
        (fun i => (π.sample i).val) g.labels u.paid (retainedRows u E) w

end
end SFM.Prior.Control

namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress.Reset LiveProgress.Reset.Projection
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)

namespace Station.FrontLaw
variable {R} {h : Large s n} {l : List (SetAt n)} {r : Reply M.I} (D : R.FrontLaw l r)
  (hf : R.Purchase (front T G C π h) (3/16) l)

structure PrimaryPlan where
  changed : (R.design h).CellSet R.center.projection.active (D.values hf) → Prop
  price : f.cache ≠ none →
    s.p 150 * Design.Pilots.weight changed ≤ 1/8 * budget π u hu b E f
  old : ∀ a, ¬ changed a →
    PortablePrimary R.picture.projection (R.design h) M
      (fun i => (π.sample i).val) g.labels u.paid (retainedRows u E) a.val

end Station.FrontLaw
end
end SFM.Prior.Control
