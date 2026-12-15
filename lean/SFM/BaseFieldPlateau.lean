module

public import SFM.Folds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Rounded plateaus on a dyadic interval

Use coordinates measured outwards from the midpoint. A middle fraction
`ε` is sent to the midpoint. Distances in either half are then transformed
by the same rule at the next smaller span. This gives a compact recursion
for the piecewise-linear change followed by nearest-mesh rounding, with a
fixed tie rule. The signs at any later fold can be read from that recursion.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Folds
noncomputable section

def span (ζ : ℝ) (n : ℕ) := (2 : ℝ) ^ n * ζ

theorem span_zero (ζ : ℝ) : span ζ 0 = ζ := by simp [span]

theorem span_succ (ζ : ℝ) (n : ℕ) : span ζ (n+1) = 2 * span ζ n := by
  rw [span, span, pow_succ']
  ring

theorem span_pos {ζ : ℝ} (hζ : 0 < ζ) (n : ℕ) : 0 < span ζ n := by
  unfold span
  positivity

/-- Distance from the new midpoint before the next subdivision. -/
def valley (ε m x : ℝ) := max 0 (|x - m| - ε * m) / (1 - ε)

/-- A value exactly on a base rounding tie goes to the left endpoint
in the current reflected coordinates. -/
def roundRamp (ε ζ : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if x ≤ ζ / 2 then 0 else ζ
  | n+1, x =>
    let m := span ζ n
    let v := roundRamp ε ζ n (valley ε m x)
    if x ≤ m then m - v else m + v

variable {ε m x y ζ : ℝ} {n : ℕ}

theorem valley_nonneg (hε : ε < 1) (m x : ℝ) : 0 ≤ valley ε m x :=
  div_nonneg (le_max_left _ _) (sub_pos.mpr hε).le

theorem valley_zero (h : |x - m| ≤ ε * m) : valley ε m x = 0 := by
  rw [valley, max_eq_left (sub_nonpos.mpr h), zero_div]

theorem valley_ends (he : 0 ≤ ε) (hε : ε < 1) (_hm : 0 ≤ m)
    (hx : 0 ≤ x) (hx' : x ≤ 2 * m) :
    |x - m| - ε * m ≤ valley ε m x ∧ valley ε m x ≤ |x - m| := by
  have hd := sub_pos.mpr hε
  have hab : |x - m| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [valley, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · rcases le_total (|x - m| - ε * m) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hd.le).trans (le_max_left _ _)
    · exact (mul_le_of_le_one_right h (sub_le_self _ he)).trans (le_max_right _ _)
  · exact max_le (mul_nonneg (abs_nonneg _) hd.le)
      (by linarith only [mul_le_mul_of_nonneg_left hab he])

theorem valley_upper (he : 0 ≤ ε) (hε : ε < 1) (hm : 0 ≤ m)
    (hx : 0 ≤ x) (hx' : x ≤ 2 * m) : valley ε m x ≤ m :=
  (valley_ends he hε hm hx hx').2.trans (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem valley_edge (hε : ε < 1) (hm : 0 ≤ m) {x : ℝ}
    (hx : |x - m| = m) : valley ε m x = m := by
  have hd := sub_pos.mpr hε
  have h : 0 ≤ m - ε * m := by nlinarith
  rw [valley, hx, max_eq_right h, div_eq_iff hd.ne']
  ring

private theorem posPart_lip (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rw [abs_le]
  have h := abs_le.mp (le_refl |x - y|)
  have hn := abs_nonneg (x - y)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]; exact h
  · rw [max_eq_right hx, max_eq_left hy]; constructor <;> linarith
  · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith
  · rw [max_eq_left hx, max_eq_left hy]; constructor <;> linarith

theorem valley_lip (hε : ε < 1) (m x y : ℝ) :
    |valley ε m x - valley ε m y| ≤ (1 - ε)⁻¹ * |x - y| := by
  have hd := sub_pos.mpr hε
  rw [valley, valley, ← sub_div, abs_div, abs_of_pos hd, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hd.le
  refine (posPart_lip _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - m) (y - m)

theorem ramp_endpoints (hε : ε < 1) (hζ : 0 < ζ) (n : ℕ) :
    roundRamp ε ζ n 0 = 0 ∧ roundRamp ε ζ n (span ζ n) = span ζ n := by
  induction n with
  | zero =>
    rw [span_zero, roundRamp, roundRamp,
      ite_eq_left (by linarith : 0 ≤ ζ/2), ite_eq_right (by linarith : ¬ζ ≤ ζ/2)]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hm := span_pos hζ n
    have h0 := valley_edge (x := 0) hε hm.le (by rw [zero_sub, abs_neg, abs_of_pos hm])
    have h1 := valley_edge (x := 2 * span ζ n) hε hm.le (by
      rw [show 2 * span ζ n - span ζ n = span ζ n by ring, abs_of_pos hm])
    simp only [span_succ, roundRamp, h0, h1, ih.2, ite_eq_left hm.le,
      ite_eq_right (by linarith : ¬ 2 * span ζ n ≤ span ζ n)]
    constructor <;> ring

theorem ramp_range (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) :
    0 ≤ roundRamp ε ζ n x ∧ roundRamp ε ζ n x ≤ span ζ n := by
  induction n generalizing x with
  | zero =>
    rw [span_zero, roundRamp]
    split <;> exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    rw [span_succ] at hx' ⊢
    have hm := span_pos hζ n
    obtain ⟨hl, hu⟩ := ih (valley_nonneg hε _ _) (valley_upper he hε hm.le hx hx')
    simp only [roundRamp]
    split <;> constructor <;> linarith

/-- The total displacement from all plateaus is bounded by a geometric
sum. Rounding contributes at most half a tick, just once. -/
theorem ramp_error (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) :
    |roundRamp ε ζ n x - x| ≤ ε * span ζ n + ζ / 2 := by
  induction n generalizing x with
  | zero =>
    rw [span_zero] at hx' ⊢
    have h := mul_nonneg he hζ.le
    rw [roundRamp, abs_le]
    split <;> constructor <;> linarith
  | succ n ih =>
    rw [span_succ] at hx' ⊢
    have hm := span_pos hζ n
    obtain ⟨hl, hu⟩ := valley_ends he hε hm.le hx hx'
    have ht := abs_le.mp (ih (valley_nonneg hε _ _) (valley_upper he hε hm.le hx hx'))
    simp only [roundRamp, abs_le]
    rcases le_or_gt x (span ζ n) with h | h
    · rw [ite_eq_left h]
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hl hu
      constructor <;> linarith
    · rw [ite_eq_right h.not_ge]
      rw [abs_of_pos (sub_pos.mpr h)] at hl hu
      constructor <;> linarith

/-- The output is an exact grid tick. -/
theorem ramp_lattice (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) :
    ∃ j : ℕ, j ≤ 2 ^ n ∧ roundRamp ε ζ n x = (j : ℝ) * ζ := by
  induction n generalizing x with
  | zero =>
    rw [roundRamp]
    split
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    rw [span_succ] at hx'
    have hm := span_pos hζ n
    obtain ⟨j, hj, hj'⟩ := ih (valley_nonneg hε _ _) (valley_upper he hε hm.le hx hx')
    rw [pow_succ]
    simp only [roundRamp, hj']
    split
    · exact ⟨2 ^ n - j, by omega,
        by rw [span, Nat.cast_sub hj, Nat.cast_pow, Nat.cast_ofNat]; ring⟩
    · exact ⟨2 ^ n + j, by omega,
        by rw [span, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring⟩

end
end SFM.BaseField
