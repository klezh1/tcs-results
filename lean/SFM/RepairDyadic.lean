module

public import SFM.RepairCenter
public import SFM.CenterUpdateAngles

/-!
# Choice of one dyadic rounding at birth

The map is monotone on the real line and fixes both bit values. Every
rounded angular position has a natural address. Subdivision by up to
seven further binary digits is allowed for threshold conventions.
-/

@[expose] public section
namespace SFM.Repair

open Finset Budget CenterUpdate Folds
open scoped Classical
noncomputable section

namespace Dyadic

def size (d : ℕ) : ℕ := 2 ^ d

def unit (d : ℕ) : ℝ := 1 / (size d : ℝ)

def index (d : ℕ) (y : ℝ) := ⌊y * size d⌋₊

def point (d : ℕ) (y : ℝ) := tick 0 (unit d) (index d y)

theorem size_pos (d : ℕ) : 0 < size d := pow_pos (by decide) _

theorem unit_pos (d : ℕ) : 0 < unit d :=
  one_div_pos.mpr (Nat.cast_pos.mpr (size_pos d))

theorem size_unit (d : ℕ) : (size d : ℝ) * unit d = 1 := by
  rw [unit, mul_one_div, div_self (Nat.cast_ne_zero.mpr (size_pos d).ne')]

@[simp] theorem index_zero (d : ℕ) : index d 0 = 0 := by simp [index]
@[simp] theorem index_one (d : ℕ) : index d 1 = size d := by simp [index]
@[simp] theorem point_zero (d : ℕ) : point d 0 = 0 := by simp [point]
@[simp] theorem point_one (d : ℕ) : point d 1 = 1 := by simp [point, tick, size_unit]

theorem index_mono (d : ℕ) : Monotone (index d) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

theorem index_le (d : ℕ) {y : ℝ} (hy : y ≤ 1) : index d y ≤ size d :=
  ((index_mono d) hy).trans_eq (index_one d)

theorem point_mono (d : ℕ) : Monotone (point d) :=
  (tick_increasing 0 (unit_pos d)).monotone.comp (index_mono d)

theorem point_close (d : ℕ) (y : ℝ) (hy : 0 ≤ y) : |point d y - y| ≤ unit d := by
  have hu := (unit_pos d).le
  have h₁ := mul_le_mul_of_nonneg_right
    (Nat.floor_le (mul_nonneg hy (Nat.cast_nonneg (size d)))) hu
  have h₂ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (y * size d)).le hu
  rw [mul_assoc y, size_unit, mul_one] at h₁ h₂
  rw [point, tick, zero_add, index]
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁, hu]⟩

def rounding (d : ℕ) : Rounding (unit d) where
  toReal := point d
  range _ hl hr := ⟨(point_zero d).symm.le.trans ((point_mono d) hl),
    ((point_mono d) hr).trans_eq (point_one d)⟩
  close y hl _ := point_close d y hl
  mono := point_mono d

theorem finer (d b : ℕ) (y : ℝ) :
    point d y = tick 0 (unit (d+b)) (index d y * 2^b) := by
  rw [point, tick, tick, unit, unit, size, size, pow_add, Nat.cast_mul, Nat.cast_mul]
  have h : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

structure Good (s : Scale) (d : ℕ) : Prop where
  lower : s.p (-32000384) ≤ unit d
  upper : unit d ≤ 2 * s.p (-32000384)

theorem choose (s : Scale) : ∃ d, Good s d := by
  have he : s.p 32000384 * s.p (-32000384) = 1 := by
    rw [s.mul, show (32000384:ℤ) + (-32000384) = 0 by decide, s.pzero]
  obtain ⟨d, hd, hd'⟩ := exists_nat_pow_near (step_of_small s 32000384 (by decide))
    (show (1:ℝ) < 2 by norm_num)
  have hs : 0 < (size d : ℝ) := Nat.cast_pos.mpr (size_pos d)
  have hd₁ : (size d : ℝ) ≤ s.p 32000384 := by simpa [size] using hd
  have hd₂ : s.p 32000384 ≤ 2 * (size d : ℝ) := by
    simpa [size, pow_succ, mul_comm] using hd'.le
  refine ⟨d, ?_, ?_⟩
  · apply (le_div_iff₀ hs).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hd₁ (s.nn _)).trans_eq he
  · apply (div_le_iff₀ hs).mpr
    rw [mul_right_comm]
    exact he.symm.le.trans (mul_le_mul_of_nonneg_right hd₂ (s.nn _))

variable {s : Scale} {d : ℕ}

theorem Good.range (h : Good s d) :
    s.p (-32000385) ≤ unit d ∧ unit d ≤ s.p (-32000383) := by
  refine ⟨(s.mono (by decide)).trans h.lower, h.upper.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 32) (s.nn _)).trans
    (s.step_le (by decide))

theorem Good.subdivisions (h : Good s d) {b : ℕ} (hb : b ≤ 7) :
    s.p (-32000384) ≤ 128 * unit (d+b) := by
  have he : unit d = (2:ℝ)^b * unit (d+b) := by
    simp only [unit, size, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, pow_add]
    field_simp
  refine h.lower.trans (he.le.trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb).trans (by norm_num))
    (unit_pos _).le

end Dyadic
end
end SFM.Repair
