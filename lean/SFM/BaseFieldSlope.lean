module

public import SFM.BaseFieldPlateau
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity

/-!
# Slope bounds for the plateaus

Before rounding, two points contract at the centre or enter halves with
stretch at most `(1-ε)⁻¹`. Opposite halves can be compared through their
shared midpoint. Thus rounding contributes a single mesh step.
-/

@[expose] public section
namespace SFM.BaseField
noncomputable section

variable {ε x y ζ : ℝ} {n : ℕ}

def stretch (ε : ℝ) (n : ℕ) := (1 - ε)⁻¹ ^ n

theorem stretch_pos (hε : ε < 1) (n : ℕ) : 0 < stretch ε n :=
  pow_pos (inv_pos.mpr (sub_pos.mpr hε)) _

theorem stretch_succ (ε : ℝ) (n : ℕ) :
    stretch ε (n+1) = stretch ε n * (1 - ε)⁻¹ := by rw [stretch, pow_succ, stretch]

theorem stretch_mono (he : 0 ≤ ε) (hε : ε < 1) {k : ℕ} (hk : k ≤ n) :
    stretch ε k ≤ stretch ε n :=
  pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨sub_pos.mpr hε, sub_le_self _ he⟩) hk

theorem stretch_le_two (hε : ε < 1) (hn : (n : ℝ) * ε ≤ 1 / 2) :
    stretch ε n ≤ 2 := by
  rw [stretch, inv_pow, inv_le_comm₀ (pow_pos (sub_pos.mpr hε) _) (by norm_num)]
  have h := one_add_mul_le_pow (a := -ε) (by linarith) n
  rw [← sub_eq_add_neg] at h
  linarith

def continuousRamp (ε ζ : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x =>
    let m := span ζ n
    let v := continuousRamp ε ζ n (valley ε m x)
    if x ≤ m then m - v else m + v

theorem continuous_endpoints (hε : ε < 1) (hζ : 0 < ζ) (n : ℕ) :
    continuousRamp ε ζ n 0 = 0 ∧ continuousRamp ε ζ n (span ζ n) = span ζ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hm := span_pos hζ n
    have h0 := valley_edge (x := 0) hε hm.le (by rw [zero_sub, abs_neg, abs_of_pos hm])
    have h1 := valley_edge (x := 2 * span ζ n) hε hm.le (by
      rw [show 2 * span ζ n - span ζ n = span ζ n by ring, abs_of_pos hm])
    simp only [span_succ, continuousRamp, h0, h1, ih.2, ite_eq_left hm.le,
      ite_eq_right (by linarith : ¬ 2 * span ζ n ≤ span ζ n)]
    constructor <;> ring

theorem rounding_error (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) :
    |roundRamp ε ζ n x - continuousRamp ε ζ n x| ≤ ζ / 2 := by
  induction n generalizing x with
  | zero =>
    rw [span_zero] at hx'
    rw [roundRamp, continuousRamp, abs_le]
    split <;> constructor <;> linarith
  | succ n ih =>
    rw [span_succ] at hx'
    have hm := span_pos hζ n
    have ht := abs_le.mp (ih (valley_nonneg hε _ _) (valley_upper he hε hm.le hx hx'))
    simp only [roundRamp, continuousRamp, abs_le]
    split <;> constructor <;> linarith

theorem continuous_lip (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hy : 0 ≤ y) (hy' : y ≤ span ζ n) :
    |continuousRamp ε ζ n x - continuousRamp ε ζ n y| ≤ stretch ε n * |x - y| := by
  induction n generalizing x y with
  | zero => simp [continuousRamp, stretch]
  | succ n ih =>
    rw [span_succ] at hx' hy'
    let m := span ζ n
    have hm : 0 < m := span_pos hζ n
    have hC := (stretch_pos hε n).le
    have side (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2 * m) :
        |continuousRamp ε ζ n (valley ε m x)| ≤ stretch ε (n+1) * |x - m| := by
      have hv := ih (valley_nonneg hε _ _) (valley_upper he hε hm.le hx hx')
        (le_refl 0) hm.le
      rw [(continuous_endpoints hε hζ n).1, sub_zero, sub_zero, abs_of_nonneg (valley_nonneg hε _ _)] at hv
      exact hv.trans ((mul_le_mul_of_nonneg_left (valley_ends he hε hm.le hx hx').2 hC).trans
        (mul_le_mul_of_nonneg_right (stretch_mono he hε (Nat.le_succ _)) (abs_nonneg _)))
    have h1 := ih (valley_nonneg hε _ _) (valley_upper he hε hm.le hx hx')
      (valley_nonneg hε _ _) (valley_upper he hε hm.le hy hy')
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (valley_lip hε _ _ _) hC)
    rw [← mul_assoc, ← stretch_succ] at h2
    have h3 := (add_le_add (side x hx hx') (side y hy hy'))
    rw [← mul_add] at h3
    change |(if x ≤ m then m - continuousRamp ε ζ n (valley ε m x)
        else m + continuousRamp ε ζ n (valley ε m x)) -
      (if y ≤ m then m - continuousRamp ε ζ n (valley ε m y)
        else m + continuousRamp ε ζ n (valley ε m y))| ≤ _
    rcases le_or_gt x m with hx1 | hx1 <;> rcases le_or_gt y m with hy1 | hy1
    · rw [ite_eq_left hx1, ite_eq_left hy1, sub_sub_sub_cancel_left, abs_sub_comm]
      exact h2
    · rw [ite_eq_left hx1, ite_eq_right hy1.not_ge]
      rw [show |x - m| + |y - m| = |x - y| by
        rw [abs_of_nonpos (sub_nonpos.mpr hx1), abs_of_pos (sub_pos.mpr hy1),
          abs_of_nonpos (sub_nonpos.mpr (hx1.trans hy1.le))]; ring] at h3
      apply le_trans _ h3
      rw [abs_le]
      constructor <;> linarith only [le_abs_self (continuousRamp ε ζ n (valley ε m x)),
        neg_le_abs (continuousRamp ε ζ n (valley ε m x)),
        le_abs_self (continuousRamp ε ζ n (valley ε m y)),
        neg_le_abs (continuousRamp ε ζ n (valley ε m y))]
    · rw [ite_eq_right hx1.not_ge, ite_eq_left hy1]
      rw [show |x - m| + |y - m| = |x - y| by
        rw [abs_of_pos (sub_pos.mpr hx1), abs_of_nonpos (sub_nonpos.mpr hy1),
          abs_of_nonneg (sub_nonneg.mpr (hy1.trans hx1.le))]; ring] at h3
      apply le_trans _ h3
      rw [abs_le]
      constructor <;> linarith only [le_abs_self (continuousRamp ε ζ n (valley ε m x)),
        neg_le_abs (continuousRamp ε ζ n (valley ε m x)),
        le_abs_self (continuousRamp ε ζ n (valley ε m y)),
        neg_le_abs (continuousRamp ε ζ n (valley ε m y))]
    · rw [ite_eq_right hx1.not_ge, ite_eq_right hy1.not_ge, add_sub_add_left_eq_sub]
      exact h2

theorem ramp_lip (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hn : (n : ℝ) * ε ≤ 1 / 2)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hy : 0 ≤ y) (hy' : y ≤ span ζ n) :
    |roundRamp ε ζ n x - roundRamp ε ζ n y| ≤ 2 * |x - y| + ζ := by
  have a := abs_le.mp (rounding_error he hε hζ hx hx')
  have b := abs_le.mp (rounding_error he hε hζ hy hy')
  have c := abs_le.mp ((continuous_lip he hε hζ hx hx' hy hy').trans
    (mul_le_mul_of_nonneg_right (stretch_le_two hε hn) (abs_nonneg _)))
  rw [abs_le]
  constructor <;> linarith

end
end SFM.BaseField
