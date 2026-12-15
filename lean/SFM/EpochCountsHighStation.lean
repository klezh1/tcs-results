module

public import SFM.EpochCountsHighBuys
public import SFM.FiniteMenuSlotQuiet

/-!
# High slot inventory with deterministic strip addresses
-/

@[expose] public section
namespace SFM.Prior.Control.High
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K) (h : Large s n)

theorem stable (G : Grid s n) (ι : Type) [Fintype ι] (h : Large s n) : Stable G ι h := by
  intro g X b A W Y P Q w _ he
  exact P.slot_quiet Q h w he

theorem buy (hp : (part G h π T C).paid u b E f) :
    R.Buys (part G h π T C) (1/16) :=
  buys R h (stable G ι h) hp

end
end SFM.Prior.Control.High
