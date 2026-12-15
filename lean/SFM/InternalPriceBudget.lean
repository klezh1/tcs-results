module

public import SFM.InternalPriceMotion
public import SFM.InternalPriceReference
public import SFM.LiveProgressTests

/-!
# Numerical margins for the two internal price tests

Both tests fit within a k^5 allowance. The movement proof only needs the
entropy part of the ordinary gain. We derive that bound from absence of
profit for the full potential, including its Huber term.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack PriceTransport Movement Real
noncomputable section

namespace Rates

variable (s : Budget.Scale)

def k := s.p 32000
def τ := s.p (-31680000)
def κ := s.p 672000
def ε := s.p (-31360000)
def allowance := s.p 160000
def gain := LiveProgress.rate s * allowance s

theorem gain_eq : gain s = s.p (-31839936) := by
  rw [gain, LiveProgress.rate, allowance, div_mul_eq_mul_div, s.mul,
    div_eq_iff (zero_lt_one.trans_le s.one_le).ne', ← s.unit, s.mul]
  rfl

theorem power (a : ℕ) : s.p (32000000 * (a : ℤ)) = s.n ^ a := by
  induction a with
  | zero => simp [s.pzero]
  | succ a ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← s.mul, ih, s.unit, pow_succ]

theorem inv_cube : 1 / k s ^ 3 = s.p (-96000) := by
  rw [k, pow_succ, sq, s.mul, s.mul, div_eq_iff (s.positive _).ne', s.mul]
  exact s.pzero.symm

theorem floor_cost : 2 * (s.p (-32000065) + ε s) ≤ s.p (-32000065) * κ s := by
  rw [κ, ε, s.mul]
  linarith only [s.mono (show (-32000065 : ℤ) ≤ -31360000 by decide),
    s.step_le (show (-31360000 : ℤ) < -32000065 + 672000 by decide), s.nn (-31360000)]

theorem two_le : 2 ≤ κ s := by
  have h := s.step_le (show (0 : ℤ) < 672000 by decide)
  rw [s.pzero] at h
  unfold κ
  linarith only [h]

theorem relative :
    4 * √(κ s * gain s) + 4 * (κ s * gain s) + 10 * ε s ≤ s.p (-15583967) := by
  have hi : κ s * gain s = s.p (-31167936) := by
    rw [κ, gain_eq, s.mul]
    rfl
  have he : √(s.p (-31167936)) = s.p (-15583968) := by
    have hx : s.p (-15583968) ^ 2 = s.p (-31167936) := by
      rw [sq, s.mul]
      rfl
    rw [← hx, Real.sqrt_sq (s.nn _)]
  rw [hi, he, ε]
  linarith only [s.mono (show (-31167936 : ℤ) ≤ -15583968 by decide),
    s.mono (show (-31360000 : ℤ) ≤ -15583968 by decide),
    s.step_le (show (-15583968 : ℤ) < -15583967 by decide), s.nn (-15583968)]

theorem movement :
    displacement (k s) (τ s) (κ s) (ε s) (gain s) ≤ s.p (-47231966) := by
  have h := mul_le_mul_of_nonneg_left (relative s)
    (mul_nonneg (mul_nonneg two_pos.le (s.nn 32000)) (s.nn (-31680000)))
  unfold displacement k τ
  refine h.trans ?_
  rw [mul_assoc 2, s.mul, mul_assoc 2, s.mul]
  have hu := s.step_le (show (32000 : ℤ) + -31680000 + -15583967 < -47231966 by decide)
  linarith only [hu, s.nn (32000 + -31680000 + -15583967)]

/-- Even a much coarser grid would work. The cap is allowed a factor
larger than nρ²² to absorb constants and logarithms. -/
theorem small {e c : ℝ} (he : e ≤ s.p (-32000000)) (hc : c ≤ s.p 32001000)
    (hn : 0 ≤ c) :
    2 * e + c * displacement (k s) (τ s) (κ s) (ε s) (gain s) ≤ (1 / k s ^ 3) / 2 := by
  have hx := mul_le_mul_of_nonneg_left (movement s) hn
  have hy : c * displacement (k s) (τ s) (κ s) (ε s) (gain s) ≤ s.p (-15000000) := by
    refine hx.trans ((mul_le_mul_of_nonneg_right hc (s.nn _)).trans ?_)
    rw [s.mul]
    exact s.mono (by decide)
  rw [inv_cube]
  linarith only [he, hy, s.mono (show (-32000000 : ℤ) ≤ -15000000 by decide),
    s.step_le (show (-15000000 : ℤ) < -96000 by decide), s.nn (-15000000)]

/-- The manuscript grid on [-n^10,n^10] has rational spacing n^(-202). -/
def priceGrid {n : ℕ} (hn : s.n = n) {C : ℝ} (hc : C ≤ s.p 32001000) : Draw.Grid C where
  a := -((n : ℝ) ^ 10)
  δ := ((n : ℝ) ^ 202)⁻¹
  m := 2 * n ^ 212
  positive := by positivity
  lo := by
    have h := hc.trans (s.mono (show (32001000 : ℤ) ≤ 32000000 * ↑(10 : ℕ) by decide))
    rw [power, hn] at h
    exact neg_le_neg h
  hi := by
    have h := hc.trans (s.mono (show (32001000 : ℤ) ≤ 32000000 * ↑(10 : ℕ) by decide))
    rw [power, hn] at h
    have hp : (0 : ℝ) < n := hn ▸ zero_lt_one.trans_le s.one_le
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      show (212 : ℕ) = 10 + 202 by decide, pow_add, mul_assoc,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]
    linarith only [h]

theorem precision {n : ℕ} (hn : s.n = n) {C : ℝ} (hc : C ≤ s.p 32001000)
    {m : ℕ} (hm : (m : ℝ) ≤ s.n) :
    (m : ℝ) * (priceGrid s hn hc).δ ≤ s.p (-32000000) := by
  have hstep : (priceGrid s hn hc).δ = s.p (-6464000000) := by
    have hp : s.p (-6464000000) * (n : ℝ) ^ 202 = 1 := by
      rw [← hn, ← power, s.mul]
      exact s.pzero
    exact (eq_inv_of_mul_eq_one_left hp).symm
  rw [hstep]
  rw [← s.unit] at hm
  refine (mul_le_mul_of_nonneg_right hm (s.nn _)).trans ?_
  rw [s.mul]
  exact s.mono (by decide)

end Rates

variable {α ι σ β Ω J U T L K E V : Type*} {Z : L → Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  (H : Family D r q Ω J) (s : Budget.Scale)

/-- This bound concerns the geometry and the size of a signed coefficient,
not the norm of any hidden price vector. -/
theorem cap_bound (hg : q.g₀⁻¹ ≤ s.p 32000705) (hw : q.w⁻¹ ≤ s.p 31999681)
    (hd : (D.depth : ℝ) ≤ s.p 1) (hR : H.R ≤ s.p 32000390) :
    priceCap H ≤ s.p 32001000 := by
  have h := mul_le_mul hd hw (inv_nonneg.mpr q.w_pos.le) (s.nn _)
  rw [s.mul] at h
  have ha := h.trans (s.mono (show (1 : ℤ) + 31999681 ≤ 32000705 by decide))
  have hb := hR.trans (s.mono (show (32000390 : ℤ) ≤ 32000705 by decide))
  unfold priceCap slabFactor
  rw [mul_assoc 2 (D.depth : ℝ) _]
  linarith only [hg, ha, hb, s.step_le (show (32000705 : ℤ) < 32001000 by decide), s.nn 32000705]

variable [Fintype U] [Fintype L] [∀ l, Fintype (Z l)] [Fintype V]

/-- Ignore only a nonnegative term of the full potential drop. The
information record and the Huber vector can use all original labels. -/
theorem entropy_of_quiet (tests : LiveProgress.Tests E) (hquiet : tests.quiet s)
    (e : E) (hq : (tests.allowance e : ℝ) ≤ Rates.allowance s)
    (μ : Resample.Law U) (t : U → T) (R : Records U L Z) (Y : V → U → Bool)
    {b : ℝ} (hb : 0 < b)
    (he : energy Y R b s.n μ.p - avg μ (fun u => energy Y R b s.n (Resample.kernel μ t u))
      ≤ tests.gain e) :
    avg μ (spent μ t R) ≤ Rates.gain s := by
  have hg := (hquiet e).trans (mul_le_mul_of_nonneg_left hq (LiveProgress.rate_pos s).le)
  rw [← mean_charge] at he
  exact (avg_mono μ (fun u _ => spent_le_charge μ t Y R hb
    (zero_lt_one.trans_le s.one_le) u)).trans (he.trans hg)

end
end SFM.InternalPrice
