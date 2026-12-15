module

public import SFM.BaseFieldFactor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# A single numerical bound for trial prices

The four parameters that may depend on a window are the list sizes,
the two separating constants, the board depth and the sorting depth.
Only their common public bound is used in the calibration threshold.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset PriceTransport Slots
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    [Fintype Z'] {R : Scene α ι B Z} {W : R.Witness Z'} {d : ℕ} {t : ℝ}

structure Sized (W : R.Witness Z') (d : ℕ) (t : ℝ) : Prop where
  one : 1 ≤ t
  sorting : (d:ℝ) ≤ t
  board : (R.depth:ℝ) ≤ t
  levels : (Sparse.levels R.n:ℝ) ≤ t
  sets : mult Z ≤ t
  ties : mult Z' ≤ t
  constant : R.C ≤ t
  measured : W.C ≤ t

namespace Sized
variable (h : Sized W d t)
include h

theorem passes_le : (R.K:ℝ) ≤ 4096 * t^4 := by
  have ht := zero_le_one.trans h.one
  rw [K,PriceTransport.passes,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 4096*t*t^3 := by gcongr; exact h.board; exact h.levels
    _ = _ := by ring

theorem pair_le : pairFactor Z R.C ≤ 2^16 * t^5 := by
  have ht := zero_le_one.trans h.one
  have hn : (Fintype.card (Option (Z × Bool)) : ℝ) ≤ 3*t := by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have hs := h.sets
    unfold mult at hs
    linarith only [h.one,hs]
  rw [pairFactor]
  calc
    _ ≤ 128 * (4*t) * (3*t)^4 := by gcongr; exact h.constant
    _ = (128*4*3^4)*t^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem collect_le : R.collectionFactor ≤ 2^31 * t^9 := by
  have ht := zero_le_one.trans h.one
  rw [collectionFactor]
  calc
    _ ≤ 8 * (4096 * t^4) * (2^16 * t^5) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h.passes_le (by norm_num)) h.pair_le
        (factor_nonneg R.one) (by positivity)
    _ = _ := by ring

theorem coefficient_le : R.coefficient ≤ 2^35 * t^10 := by
  have ht := zero_le_one.trans h.one
  have hm : 0 ≤ mult Z := Nat.cast_nonneg _
  change R.collectionFactor * (1 + 8 * mult Z) ≤ _
  calc
    _ ≤ 2^31 * t^9 * (9*t) :=
      mul_le_mul h.collect_le (by linarith only [h.one,h.sets]) (by positivity) (by positivity)
    _ = (2^31 * 9) * t^10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem tie_le : tieCoefficient W ≤ 2^22 * t^8 := by
  have ht := zero_le_one.trans h.one
  have hm : 0 ≤ mult Z' := Nat.cast_nonneg _
  have hw := zero_le_one.trans W.one
  rw [tieCoefficient,Witness.tieRate]
  calc
    _ ≤ 8 * (4096*t^4) * (128*t*t^3) := by
      gcongr
      · exact h.passes_le
      · exact h.measured
      · exact h.ties
    _ = _ := by ring

set_option maxHeartbeats 700000 in
theorem factor_le : factor W d ≤ 2^48 * t^13 := by
  have ht := zero_le_one.trans h.one
  have hm : 0 ≤ mult Z := Nat.cast_nonneg _
  have hcol := R.collectionFactor_nn
  have hcoef := R.coefficient_nn
  have h₁ : (d:ℝ) * (28 * mult Z)^2 * R.coefficient ≤ 2^45 * t^13 := by
    calc
      _ ≤ t * (28*t)^2 * (2^35 * t^10) := by
        gcongr
        · exact h.sorting
        · exact h.sets
        · exact h.coefficient_le
      _ = (28^2*2^35) * t^13 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h₂ : (28 * mult Z)^2 * R.collectionFactor * (1 + 30 * mult Z) ≤
      2^46 * t^12 := by
    calc
      _ ≤ (28*t)^2 * (2^31*t^9) * (31*t) := by
        refine mul_le_mul ?_ (by linarith only [h.one,h.sets]) (by positivity) (by positivity)
        gcongr
        · exact h.sets
        · exact h.collect_le
      _ = (28^2*2^31*31) * t^12 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [factor]
  linarith only [h₁,h₂,h.collect_le,h.tie_le,one_le_pow₀ h.one (n := 13),
    pow_le_pow_right₀ h.one (show 9 ≤ 13 by decide),
    pow_le_pow_right₀ h.one (show 8 ≤ 13 by decide),
    pow_le_pow_right₀ h.one (show 12 ≤ 13 by decide)]

theorem value_le : 16 * mult Z * factor W d ≤ 2^52 * t^14 := by
  have ht := zero_le_one.trans h.one
  have hm : 0 ≤ mult Z := Nat.cast_nonneg _
  calc
    _ ≤ 16 * t * (2^48 * t^13) := by
      exact (mul_le_mul_of_nonneg_left h.factor_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.sets
          (by norm_num)) (by positivity))
    _ = _ := by ring

end Sized
end
end SFM.BaseField.Scene
