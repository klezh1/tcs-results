module

public import SFM.MeasuredSampleVisitTariff
public import SFM.RelativeGainFrontBuy
public import SFM.InformationCostGuardPair
public import SFM.RestrictionAuditPreMenu

/-!
# Physical purchases at all paid stations

The first calibration writes a bank at the birth model. A later reset
draws against that same bank. A change to the low positions alone
requires a deterministic purchase and keeps the earlier price.
The inventory need only assert that a receipt exists on the current
transcript. There is no input-dependent information in the cache flag.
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

def stock (T : ℕ) (G : Grid s n) (C : Ground n → Type) (M : FiniteMenu.Global n)
    (π : Input n ι) (h : Large s n) :=
  (front T G C π h).pair (pricePart T G C M π h)

namespace Station
variable (R : Station (stock T G C M π h).inventory M π hn t u hu b E f K)
include R

theorem half_front : R.Buys (front T G C π h) (1/2) :=
  (R.buy_front h ((stock T G C M π h).extract R.work).1).weaken (by norm_num)

theorem do_buy (B : Type) [Fintype B] (hm : M.Ready) (save : C g) :
    ∃ p : Refresh.CachePlan ι B M (C g), R.bought p := by
  by_cases hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E
  · exact R.read_tariff B h (front T G C π h) hm.setup hr
      ((stock T G C M π h).extract R.work).2 R.half_front save
      (fun _ _ _ _ hp hq _ => ⟨hp,hq⟩)
  · exact R.buy_pair B R.half_front hr save

theorem do_keep (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) :
    R.current ∧ (stock T G C M π h).paid u b E R.nextFile :=
  R.current_pair R.half_front ha

end Station
end
end SFM.Prior.Control
