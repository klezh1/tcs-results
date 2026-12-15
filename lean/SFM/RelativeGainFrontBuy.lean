module

public import SFM.RelativeGainFrontCost
public import SFM.FiniteMenuSlotRepair

/-!
# The price of all deterministic pressure measurements

The strongest per-slot statement is needed only on resets with a
surviving nonempty bundle. The two-register view gives the before and
after address lists, with the same birth law and nested marks.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)

namespace SparseStock
variable (h : Large s n)

theorem repairs (G : Grid s n) (ι : Type) [Fintype ι] (h : Large s n) : Repairs G ι h := by
  intro g X b Y W A Z P Q he hz w _ hw
  exact P.slot_repair Q h he hz w hw

theorem buy (hp : (part G h π T C).paid u b E f) :
    R.Buys (part G h π T C) (1/8) :=
  paired R h (repairs G ι h) hp

end SparseStock

namespace Station
variable (h : Large s n)

theorem buy_front (hf : (front T G C π h).paid u b E f) :
    R.Buys (front T G C π h) (3/16) :=
  R.purchase_front h (SparseStock.repairs G ι h) hf

theorem free_front (hf : (front T G C π h).paid u b E f)
    (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) :
    (front T G C π h).paid u b E R.nextFile :=
  (R.buy_front h hf).free ha

end Station
end
end SFM.Prior.Control
