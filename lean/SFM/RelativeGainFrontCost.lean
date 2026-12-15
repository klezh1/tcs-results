module

public import SFM.RelativeGainFrontReceipt
public import SFM.RelativeGainStockPrice
public import SFM.EpochCountsHighStation
public import SFM.PriorPurchase

/-!
# Combining deterministic purchases

The threshold and primary readings share a charge. Low and high sparse
slots each consume another sixteenth of the allowance. On a free visit
all three lists are empty, so the current deterministic observations
are already available.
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

def Repairs (G : Grid s n) (ι : Type) [Fintype ι] (h : Large s n) :=
  ∀ {g : Ground n} {X : ι → SetAt n} {b} {Y W A Z : MemoryAt s G ι g}
    (P : MemoryAt.View X b Y W) (Q : MemoryAt.View X b A Z),
    Y.base.μ = A.base.μ → (Y.next X b P.ready).old ⊆ (A.next X b Q.ready).old →
    ∀ w : MemoryAt.Position G g, G.radius w.1 ≤ s.p (-960000) →
    Y.piece X b w = A.piece X b w → (((Q.slot h w \ P.slot h w).card) : ℝ) ≤ s.p 24277600

theorem bounds (hr : Repairs G ι h) :
    LowBook.Bounds (LowBook.slots G ι h) := by
  constructor
  · intro _ _ _ _ _ P
    exact P.low_builds h
  · intro _ _ _ _ _ _ P Q w _ he
    exact P.slot_quiet Q h w he
  · exact hr

theorem paired (hr : Repairs G ι h) (hp : (part G h π T C).paid u b E f) :
    R.Buys (part G h π T C) (1/8) :=
  ((LowBook.buy R (LowBook.slots G ι h) (bounds h hr) hp.1).pair
    (High.buy R h hp.2)).weaken (by norm_num)

end SparseStock

namespace Station
variable (h : Large s n)

theorem purchase_front (hr : SparseStock.Repairs G ι h)
    (hf : (front T G C π h).paid u b E f) :
    R.Buys (front T G C π h) (3/16) :=
  ((R.buy_primary_cuts h hf.1.1 hf.1.2).pair
    (SparseStock.paired R h hr hf.2)).weaken (by norm_num)

end Station
end
end SFM.Prior.Control
