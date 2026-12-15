module

public import SFM.Budget
public import SFM.MovementMetric

/-!
# Explicit cost of the representative-price experiment

All exponents use the same units as the query accounting. The expected
charge is at most Qρ²/n. The witness count is allowed to be half the
density threshold, and the four geometric comparisons have room for
constant losses.
-/

@[expose] public section
namespace SFM.PriceTransport
open Movement
noncomputable section

variable (s : Budget.Scale) {A : Factors}

structure GeometryBound (s : Budget.Scale) (A : Factors) : Prop where
  short : A.short ≤ s.p 800001
  floor : A.floor ≤ s.p 31232001
  regular : A.regular ≤ s.p 15872001
  dense : A.dense ≤ s.p 16128513
  ordinary : A.ordinaryScale ≤ s.p 1
  retained : A.retainedScale ≤ s.p 672000

private theorem mul {x y : ℝ} {a b c : ℤ} (hx : x ≤ s.p a) (hy : y ≤ s.p b) (hy' : 0 ≤ y)
    (h : a + b ≤ c) : x * y ≤ s.p c :=
  (mul_le_mul hx hy hy' (s.nn _)).trans ((s.mul _ _).le.trans (s.mono h))

private theorem sqrt {x : ℝ} {a b : ℤ} (hx : x ≤ s.p a) (h : a ≤ b + b) :
    Real.sqrt x ≤ s.p b := by
  rw [Real.sqrt_le_iff, sq, s.mul]
  exact ⟨s.nn _, hx.trans (s.mono h)⟩

private theorem rate_le {x : ℝ} {a b : ℤ} (hx : x ≤ s.p a)
    (h : a ≤ b + b) (hb : b ≤ 0) :
    rate x ≤ s.p (b + 1) := by
  have h' := sqrt s hx h
  have h'' := hx.trans (s.mono (show a ≤ b by omega))
  have ht := s.step_le (show b < b + 1 by omega)
  unfold rate
  linarith only [h', h'', ht, s.nn b]

theorem gain_bound {Q : ℝ} (hq : Q ≤ s.p 1) :
    s.p 64 / s.n * Q ≤ s.p (-31999935) := by
  have hn : 0 < s.n := zero_lt_one.trans_le s.one_le
  rw [div_mul_eq_mul_div, div_le_iff₀ hn, ← s.unit, s.mul]
  exact s.combine hq (by decide)

theorem witness_count {m : ℝ} (hm : (s.n / s.p 320000) / 2 ≤ m) : s.p 31679999 ≤ m := by
  refine le_trans ?_ hm
  rw [le_div_iff₀ two_pos, le_div_iff₀ (s.positive _), mul_right_comm, s.mul, ← s.unit]
  change s.p 31999999 * 2 ≤ s.p 32000000
  linarith only [s.step_le (show (31999999 : ℤ) < 32000000 by decide), s.nn 31999999]

theorem motion_budget {b m J r : ℝ} (hA : GeometryBound s A)
    (hb' : b ≤ s.p (-960000))
    (hm : s.p 31679999 ≤ m)
    (hj : 0 ≤ J) (hj' : J ≤ s.p (-31999935))
    (hr : 0 ≤ r) (hr' : r ≤ s.p (-31360000)) :
    price A b s.n m J (2 * r) ≤ s.p (-127960) := by
  have hn := zero_lt_one.trans_le s.one_le
  have hm' := lt_of_lt_of_le (s.positive _) hm
  have hmJ : 0 ≤ s.n * J / m := div_nonneg (mul_nonneg hn.le hj) hm'.le
  have hd : s.n * J / m ≤ s.p (-31679934) := by
    rw [div_le_iff₀ hm']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (s.nn _))
    rw [s.mul, ← s.unit]
    exact s.combine hj' (by decide)
  have hrd := rate_le s (mul s hA.retained hj' hj (show (672000 : ℤ) + -31999935 ≤
    -31327935 by decide)) (show (-31327935 : ℤ) ≤ -15663967 + -15663967 by decide)
    (by decide)
  have hor := rate_le s (mul s hA.ordinary hj' hj (show (1 : ℤ) + -31999935 ≤
    -31999934 by decide)) (show (-31999934 : ℤ) ≤ -15999967 + -15999967 by decide)
    (by decide)
  have hden := sqrt s (mul s hb' hd hmJ (show (-960000 : ℤ) + -31679934 ≤
    -32639934 by decide)) (show (-32639934 : ℤ) ≤ -16319967 + -16319967 by decide)
  have hret : rate (A.retainedScale * J) + 2 * (2 * r) ≤ s.p (-15663965) := by
    have hr'' := hr'.trans (s.mono (show (-31360000 : ℤ) ≤ -15663966 by decide))
    change rate (A.retainedScale * J) ≤ s.p (-15663966) at hrd
    linarith only [hrd, hr'', s.step_le (show (-15663966 : ℤ) < -15663965 by decide),
      s.nn (-15663966)]
  have hs := mul s hA.short hret (add_nonneg (rate_nonneg (mul_nonneg A.hg hj))
    (mul_nonneg two_pos.le (mul_nonneg two_pos.le hr)))
    (show (800001 : ℤ) + -15663965 ≤ -127961 by decide)
  have hf := mul s hA.floor hr' hr (show (31232001 : ℤ) + -31360000 ≤ -127961 by decide)
  have ho := mul s hA.regular hor (rate_nonneg (mul_nonneg A.ho hj))
    (show (15872001 : ℤ) + (-15999967 + 1) ≤ -127961 by decide)
  have hq := mul s hA.dense hden (Real.sqrt_nonneg _)
    (show (16128513 : ℤ) + -16319967 ≤ -127961 by decide)
  have hw := mul s hA.dense hd hmJ (show (16128513 : ℤ) + -31679934 ≤ -127961 by decide)
  unfold price
  linarith only [hs, hf, ho, hq, hw, s.nn (-127961),
    s.step_le (show (-127961 : ℤ) < -127960 by decide)]

theorem exterior_budget {ε η c d : ℝ}
    (he : ε ≤ s.p (-96001)) (hη : η ≤ s.p (-96001))
    (hc : 0 ≤ c) (hc' : c ≤ s.p 1025) (hd : d ≤ s.p (-127960)) :
    ε + η + c * d ≤ 1 / s.p 32000 ^ 3 := by
  have h₃ : 1 / s.p 32000 ^ 3 = s.p (-96000) := by
    rw [pow_succ, sq, s.mul, s.mul, div_eq_iff (s.positive _).ne', s.mul]
    exact s.pzero.symm
  rw [h₃]
  have hcd := (mul_le_mul_of_nonneg_left hd hc).trans
    (mul s hc' (le_refl _) (s.nn _) (show (1025 : ℤ) + -127960 ≤ -96001 by decide))
  linarith only [he, hη, hcd, s.step_le (show (-96001 : ℤ) < -96000 by decide), s.nn (-96001)]

end
end SFM.PriceTransport
