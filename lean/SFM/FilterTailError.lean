module

public import SFM.FilterParameters

/-!
# A uniform one-shot probability bound for the preliminary sample
-/

@[expose] public section
namespace SFM.FilterTail
open Budget

theorem tail_error (s : Scale) : Real.exp (-logTail s) ≤ 1 / (2 * s.n ^ 200) := by
  have hn : 0 < s.n := zero_lt_one.trans_le s.one_le
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 32) s.step
  rw [Real.log_rpow hn] at h
  have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by
    simpa using InformationCost.log_lower (n := 2) (by decide)
  have hl : 200 ≤ Real.log s.n := by
    linarith only [h, h₂, Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≤ 32)]
  have he : Real.log (2 * s.n ^ 200) ≤ logTail s := by
    rw [logTail, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) hn.ne']
    norm_num
    nlinarith only [hl, h₂]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) ((Real.exp_log (by positivity)).symm.le.trans
    (Real.exp_le_exp.mpr he))

end SFM.FilterTail
