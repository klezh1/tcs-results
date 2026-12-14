module

public import SFM.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The quantitative implications at the end of the SFM argument

All powers below are actual real powers of n. An integer exponent in `p`
stands for a multiple of 1/32000000. A fixed subpower factor in a hypothesis
may be bounded by n^(1/32000000) for sufficiently large n. The numerical
implications are finite, with explicit assumptions on n and the coefficients.

These proofs check the assembly of the estimates. The production of the
input inequalities by the algorithm is a separate question.
-/

@[expose] public section

namespace SFM.Budget

noncomputable section

/-- The large-n hypothesis used to absorb fixed sums. -/
structure Scale where
  n : ℝ
  one_le : 1 ≤ n
  step : 32 ≤ n ^ ((1 : ℝ) / 32000000)

namespace Scale

variable (s : Scale)

def p (i : ℤ) : ℝ := s.n ^ ((i : ℝ) / 32000000)

theorem positive (a : ℤ) : 0 < s.p a :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one s.one_le) _

theorem nn (a : ℤ) : 0 ≤ s.p a := (s.positive a).le

theorem pzero : s.p 0 = 1 := by simp [p]

theorem unit : s.p 32000000 = s.n := by norm_num [p]

theorem cap : s.p 63999968 = s.n ^ ((2 : ℝ) - 1 / 1000000) := by
  unfold p
  congr 1
  norm_num

theorem mono {a b : ℤ} (h : a ≤ b) : s.p a ≤ s.p b := by
  apply Real.rpow_le_rpow_of_exponent_le s.one_le
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)

theorem mul (a b : ℤ) : s.p a * s.p b = s.p (a + b) := by
  rw [p, p, p, Int.cast_add, add_div, Real.rpow_add (lt_of_lt_of_le zero_lt_one s.one_le)]

theorem step_le {a b : ℤ} (h : a < b) : 32 * s.p a ≤ s.p b := by
  have h1 : 32 ≤ s.p 1 := by simpa [p] using s.step
  calc
    _ ≤ s.p 1 * s.p a := mul_le_mul_of_nonneg_right h1 (s.nn a)
    _ = _ := s.mul 1 a
    _ ≤ _ := s.mono (by omega)

theorem small {a : ℤ} (h : a < 0) : s.p a ≤ 1 / 32 := by
  have ht := s.step_le h
  rw [s.pzero] at ht
  linarith

theorem combine {x : ℝ} {a b c : ℤ} (hx : x ≤ s.p a) (h : b + a ≤ c) :
    s.p b * x ≤ s.p c := by
  calc
    _ ≤ s.p b * s.p a := mul_le_mul_of_nonneg_left hx (s.nn b)
    _ = _ := s.mul b a
    _ ≤ _ := s.mono h

theorem absorb {x u : ℝ} {a b c : ℤ} (hx : 0 ≤ x) (hu : u ≤ s.p a)
    (hfeedback : x ≤ u + s.p b * x) (hb : b < 0) (hc : a < c) :
    x ≤ s.p c := by
  have ht := mul_le_mul_of_nonneg_right (s.small hb) hx
  linarith [s.step_le hc, s.nn a]

end Scale

/-- Expected normalized quantities at a single live history.
`exchange` includes the base widths. `slab` is the additional slab width.
The sum at the end is an equality of expectations of ratios. -/
structure Charges where
  slack : ℝ
  slab : ℝ
  base : ℝ
  exchange : ℝ
  endpoint : ℝ
  transport : ℝ
  cap : ℝ
  slack_nn : 0 ≤ slack
  slab_nn : 0 ≤ slab
  base_nn : 0 ≤ base
  exchange_nn : 0 ≤ exchange
  endpoint_nn : 0 ≤ endpoint
  transport_nn : 0 ≤ transport
  cap_nn : 0 ≤ cap
  total : exchange + slab + endpoint + cap = 1

/-- The estimates at a nonterminal history in the absence of a profitable
test. One step bounds any one fixed subpower factor for sufficiently large
n. In these units ρ has exponent 32 and k has exponent 32000. The entries
include the coefficients of the endpoint and transport terms. -/
structure Stagnant (s : Scale) (v : Charges) : Prop where
  slabs : v.slab ≤ s.p (-255679) * v.slack
  base : v.base ≤ s.p (-127) * v.slack + s.p (-319) * v.slab
  exchange : v.exchange ≤ v.base + s.p (-7) * v.slack
  slack : v.slack ≤ s.p 1 * (v.exchange + v.slab) + s.p (-63999)
  reserve : v.endpoint + v.transport ≤
    s.p 1 * (v.exchange + v.slab) + s.p (-63999)
  cap : v.cap ≤ s.p 65 * (v.transport + v.exchange)

variable {s : Scale} {v : Charges}

private theorem normalized_mass (h : Stagnant s v) :
    v.exchange + v.slab ≤ s.p (-6) * v.slack := by
  have hs := h.slabs.trans (mul_le_mul_of_nonneg_right
    (s.mono (show (-255679 : ℤ) ≤ -7 by decide)) v.slack_nn)
  have hj := mul_le_mul_of_nonneg_right (s.mono (show (-127 : ℤ) ≤ -7 by decide)) v.slack_nn
  have hk := mul_le_mul_of_nonneg_right (s.mono (show (-319 : ℤ) ≤ 0 by decide)) v.slab_nn
  rw [s.pzero, one_mul] at hk
  have hp := mul_le_mul_of_nonneg_right
    (s.step_le (show (-7 : ℤ) < -6 by decide)) v.slack_nn
  linarith [h.base, h.exchange, v.slab_nn]

/-- The permutation and price estimates at a single history contradict
the unit sum of the four normalized charges. -/
theorem no_stagnation (h : Stagnant s v) : False := by
  have hm := normalized_mass h
  have hf := mul_le_mul_of_nonneg_left hm (s.nn 1)
  rw [← mul_assoc, s.mul, show (1:ℤ) + -6 = -5 by decide] at hf
  have hs : v.slack ≤ s.p (-63999) + s.p (-5) * v.slack := by linarith [h.slack]
  have hx : v.slack ≤ s.p (-63998) :=
    s.absorb v.slack_nn (le_refl _) hs (by decide) (by decide)
  have ht : v.endpoint + v.transport ≤ s.p (-63997) := by
    have hu : s.p 1 * (v.exchange + v.slab) ≤ s.p (-63999) :=
      hf.trans (s.combine hx (by decide))
    linarith [s.step_le (show (-63999:ℤ) < -63997 by decide), s.nn (-63999), h.reserve]
  have hu : v.exchange + v.slab ≤ s.p (-63997) := hm.trans (s.combine hx (by decide))
  have hk : v.transport + v.exchange ≤ s.p (-63996) := by
    linarith [v.slab_nn, v.endpoint_nn, s.step_le (show (-63997:ℤ) < -63996 by decide),
      s.nn (-63997)]
  have hc : v.cap ≤ s.p (-63931) := h.cap.trans (s.combine hk (by decide))
  linarith [v.total, v.transport_nn, s.small (show (-63931:ℤ) < 0 by decide),
    s.small (show (-63997:ℤ) < 0 by decide)]

/-! ## The stopped query count -/

/-- Counts before using any bound on cumulative rejection. The conditional
rejection cap is k^20/n and the bound per epoch is P k^16/n. -/
structure Feedback (s : Scale) (epochs rejected : ℝ) : Prop where
  starts : epochs ≤ s.p 1 * (s.p 32000024 + s.p 31360000 * rejected)
  filter : rejected ≤ s.p 1 * s.p (-31488000) * epochs
  epochs_nn : 0 ≤ epochs
  rejected_nn : 0 ≤ rejected

/-- Charging all epoch expirations and all removals in the same run. -/
theorem feedback_bounds {epochs rejected : ℝ} (h : Feedback s epochs rejected) :
    rejected ≤ s.p 512027 ∧ epochs ≤ s.p 32000026 := by
  have h₁ : epochs ≤ s.p 32000025 + s.p 31360001 * rejected := by
    have a := h.starts
    rw [mul_add, s.mul, ← mul_assoc, s.mul] at a
    exact a
  have h₂ : rejected ≤ s.p (-31487999) * epochs := by
    have a := h.filter
    rw [s.mul] at a
    exact a
  have h₃ : rejected ≤ s.p 512026 + s.p (-127998) * rejected := by
    have a := mul_le_mul_of_nonneg_left h₁ (s.nn (-31487999))
    rw [mul_add, s.mul, ← mul_assoc, s.mul] at a
    exact h₂.trans a
  have hr : rejected ≤ s.p 512027 :=
    s.absorb h.rejected_nn (le_refl _) h₃ (by decide) (by decide)
  have he := s.combine (b := 31360001) (c := 32000025) hr (by decide)
  exact ⟨hr, by linarith [s.step_le (show (32000025:ℤ) < 32000026 by decide), s.nn 32000025]⟩

/-- Expected charges of the stopped process including the completed last
batch. The rates are n/ρ² per unit of information and n/ρ² per epoch,
n²/k⁷ installed members and at most n k^82 resets. The unit repair charge
has exponent 2/3 + 92/1000 + 12/1000000 rounded up by one grid step. -/
structure Accounts (s : Scale) where
  epochs : ℝ
  rejected : ℝ
  cycle : Feedback s epochs rejected
  tests : ℝ
  births : ℝ
  inserted : ℝ
  repairs : ℝ
  tests_le : tests ≤ s.p 1 * s.p 31999936 * (s.p 32000000 + s.p 31360000 * rejected)
  births_le : births ≤ s.p 1 * s.p 31999936 * epochs
  inserted_le : inserted ≤ s.p 1 * s.p 63776000
  repairs_le : repairs ≤ s.p 1 * s.p 34624000 * s.p 24277718

def Accounts.total (a : Accounts s) : ℝ :=
  a.tests + a.births + a.inserted + a.repairs

/-- Leaves four grid steps before the hard cap. -/
theorem total_bound (a : Accounts s) : a.total ≤ s.p 63999964 := by
  obtain ⟨hr, he⟩ := feedback_bounds a.cycle
  have h₁ : a.tests ≤ s.p 63999963 := by
    have hr' : s.p 31360000 * a.rejected ≤ s.p 32000000 := s.combine hr (by decide)
    have hu : s.p 32000000 + s.p 31360000 * a.rejected ≤ s.p 32000001 := by
      linarith [s.step_le (show (32000000:ℤ) < 32000001 by decide), s.nn 32000000]
    refine a.tests_le.trans ?_
    rw [s.mul]
    exact s.combine hu (by decide)
  have h₂ : a.births ≤ s.p 63999963 := by
    refine a.births_le.trans ?_
    rw [s.mul]
    exact s.combine he (by decide)
  have h₃ : a.inserted ≤ s.p 63999963 := a.inserted_le.trans (s.combine (le_refl _) (by decide))
  have h₄ : a.repairs ≤ s.p 63999963 := by
    refine a.repairs_le.trans ?_
    rw [s.mul, s.mul]
    exact s.mono (by decide)
  unfold Accounts.total
  linarith [s.step_le (show (63999963:ℤ) < 63999964 by decide), s.nn 63999963]

/-- Use the expected charge including the final overshoot. -/
theorem exhausted_bound (a : Accounts s) {exhausted : ℝ}
    (h : s.p 63999968 * exhausted ≤ a.total) : exhausted ≤ s.p (-4) := by
  apply le_of_mul_le_mul_left _ (s.positive 63999968)
  rw [s.mul]
  exact h.trans (total_bound a)

/-- Non-budget errors consist of failed virtual checks, permanent
identifications and a single return under the conditional law. -/
theorem prior_success (a : Accounts s) {success exhausted other : ℝ}
    (h : s.p 63999968 * exhausted ≤ a.total) (ho : other ≤ 1 / 20)
    (he : 1 - success ≤ exhausted + other + s.p (-32) + s.p (-31360000)) :
    4 / 5 ≤ success := by
  linarith [exhausted_bound a h, s.small (show (-4:ℤ) < 0 by decide),
    s.small (show (-32:ℤ) < 0 by decide), s.small (show (-31360000:ℤ) < 0 by decide)]

end

end SFM.Budget
