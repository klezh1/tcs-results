module

public import SFM.EpochCountsPurchase
public import SFM.EpochCountsStockCost
public import SFM.FiniteMenuSlot

/-!
# Price of the actual strip shelf at a station

Only relevant windows require fresh addresses. Even the larger list of
all occupied windows fits within the allotted fraction of the per-label
charge. This holds for high and low slots alike.
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt.View
open Finset Budget RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W : MemoryAt s G ι g} (P : View X b A W) (h : Large s n)

theorem slot_price (w : Position G g) :
    ((P.slot h w).card : ℝ) ≤ 1/8 * s.p 1 * ((A.piece X b w).card : ℝ) := by
  rw [← P.active w]
  exact (Nat.cast_le.mpr (card_le_card (P.slot_sub h w))).trans
    (Strips.slot_cost (P.strips h) _ h P.birth.card (P.design h).sheets.limit w)

theorem builds : A.Builds X b (P.slot h) (1/8 * s.p 1) :=
  fun w _ => P.slot_price h w

end
end SFM.Prior.Control.MemoryAt.View
