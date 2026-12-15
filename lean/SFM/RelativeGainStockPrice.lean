module

public import SFM.EpochCountsSlotPrice

/-!
# Splitting the stock budget across both height ranges

A shelf uses thirteen powers of the logarithmic overhead for every
label. The fourteenth absorbs a factor of sixteen.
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

theorem low_builds : A.Builds X b (P.slot h) (1/16 * s.p 1) := by
  intro w _
  rw [← P.active w]
  let proj := RelativeGain.Masks.project (compose g.labels A.E.live.labels)
    P.projection.active.layout.A
  have hs := (card_le_card (P.slot_sub h w)).trans
    (Strips.stock_bound (P.strips h) proj h P.birth.card (P.design h).sheets.limit w)
  have hc := Nat.cast_le (α := ℝ) |>.mpr hs
  rw [Nat.cast_mul,Nat.cast_pow] at hc
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have ht : (16:ℝ) ≤ overhead n := by
    exact_mod_cast (show 16 ≤ 2^20 by decide).trans (overhead_min n)
  have hb := mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (overhead n)) 13)
  rw [← pow_succ'] at hb
  linarith only [hb.trans (h.cost _ (by decide))]

end
end SFM.Prior.Control.MemoryAt.View
