module

public import SFM.ExperimentBudget
public import SFM.Budget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dyadic scales and the cost of padding the information records

For a time horizon at most n^C, the entropy estimate uses a regularizing
mass n^(-C-5) at every slot. All scales from just below n^(-3) to two are
included, even when there is no edge to register at a scale. The logarithmic
factors are bounded before using a single grid step of the exponent budget.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Real Filter Budget Information

noncomputable section

abbrev Levels (n : ℕ) := Fin (Nat.log 2 (n^3) + 3)

def unit {n : ℕ} (l : Levels n) : ℝ := 2 / (2 : ℝ)^l.val

def pad (n C : ℕ) : ℝ := 1 / (n : ℝ)^(C+5)

def logs (n C : ℕ) : ℝ := ((C : ℝ) + 16) * log n

variable {n C N : ℕ}

theorem unit_pos (l : Levels n) : 0 < unit l := by
  unfold unit
  positivity

theorem unit_ge (hn : 2 ≤ n) (l : Levels n) :
    1 / (2 * (n : ℝ)^3) ≤ unit l := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : (2 : ℝ)^Nat.log 2 (n^3) ≤ (n : ℝ)^3 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n^3 ≠ 0 by positivity)
  have hl : l.val ≤ Nat.log 2 (n^3) + 2 := Nat.le_of_lt_succ l.isLt
  have hm := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hl
  rw [pow_add] at hm
  unfold unit
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- A disagreement at least n^(-3) always has a covering dyadic scale,
within a factor two. The extra bottom level handles powers of two as well. -/
theorem round_up (hn : 2 ≤ n) {x : ℝ} (hx : 1 / (n : ℝ)^3 ≤ x) (hx' : x ≤ 2) :
    ∃ l : Levels n, x ≤ unit l ∧ unit l ≤ 2 * x := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlast : 2 / (2 : ℝ)^(Nat.log 2 (n^3) + 2) ≤ x := by
    refine le_trans ?_ hx
    have hic : (n : ℝ)^3 < (2 : ℝ)^(Nat.log 2 (n^3) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two (n^3)
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2 : ℝ)]
    linarith
  have h : ∃ j : ℕ, 2 / (2 : ℝ)^j ≤ x := ⟨_, hlast⟩
  have hj : Nat.find h ≤ Nat.log 2 (n^3) + 2 := Nat.find_min' h hlast
  have hj' : 2 / (2 : ℝ)^(Nat.find h) ≤ x := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    refine ⟨⟨0, by omega⟩, by simpa [unit] using hx', ?_⟩
    rw [he] at hj'
    norm_num [unit] at hj' ⊢
    linarith
  | succ j =>
    have hmin := Nat.find_min h (m := j) (by omega)
    refine ⟨⟨j, by omega⟩, (lt_of_not_ge hmin).le, ?_⟩
    rw [he, pow_succ, ← div_div] at hj'
    exact (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hj' |>.trans_eq (mul_comm _ _)

private theorem log_two : (1:ℝ) / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem log_lower (hn : 2 ≤ n) : (1:ℝ) / 2 ≤ log n :=
  log_two.trans (log_le_log (by norm_num) (by exact_mod_cast hn))

private theorem log_cast_le {m : ℕ} (hm : 0 < m) :
    (Nat.log 2 m : ℝ) ≤ 2 * log m := by
  have h : (2:ℝ)^Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
  have hw := log_le_log (by positivity) h
  rw [log_pow] at hw
  linarith [mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg (α := ℝ) (Nat.log 2 m))]

theorem logs_base (hn : 2 ≤ n) : 16 * log n ≤ logs n C := by
  unfold logs
  exact mul_le_mul_of_nonneg_right (by simp) (by linarith [log_lower hn])

theorem logs_ge (hn : 2 ≤ n) : 1 ≤ logs n C := by
  linarith [logs_base (C := C) hn, log_lower hn]

theorem levels_le (hn : 2 ≤ n) : (Fintype.card (Levels n) : ℝ) ≤ logs n C := by
  have hn' : 0 < n := by omega
  have h := log_cast_le (m := n^3) (by positivity)
  rw [Nat.cast_pow, log_pow] at h
  simp only [Levels, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at h ⊢
  linarith [logs_base (C := C) hn, log_lower hn]

theorem label_log_le (hn : 2 ≤ n) {m : ℕ} (hm : m ≤ 2 * n) :
    (Nat.log 2 m : ℝ) ≤ logs n C := by
  have hn' : 0 < n := by omega
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have h := log_cast_le (m := 2*n) (by positivity)
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hp.ne'] at h
  have h' : (Nat.log 2 m : ℝ) ≤ Nat.log 2 (2*n) := by
    exact_mod_cast Nat.log_mono_right hm
  linarith [logs_base (C := C) hn, log_lower hn,
    log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by exact_mod_cast hn)]

theorem pad_pos (hn : 2 ≤ n) : 0 < pad n C := by
  have hn' : 0 < n := by omega
  unfold pad
  positivity

theorem pad_le (hn : 2 ≤ n) : pad n C ≤ 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact one_div_le_one_div_of_le one_pos (one_le_pow₀ h) |>.trans_eq (one_div_one)

theorem log_pad_le (hn : 2 ≤ n) : log (1 / pad n C) ≤ logs n C := by
  rw [pad, one_div_one_div, log_pow, Nat.cast_add, Nat.cast_ofNat, logs]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [log_lower hn])

theorem padding_cost (hn : 2 ≤ n) (hN : N ≤ n^C) (l : Levels n) :
    (N : ℝ) * (2 * pad n C) / unit l ≤ 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hN' : (N : ℝ) ≤ (n : ℝ)^C := by exact_mod_cast hN
  rw [div_le_iff₀ (unit_pos l), one_mul]
  refine (mul_le_mul_of_nonneg_right hN' (mul_nonneg (by norm_num)
    (pad_pos hn).le)).trans (le_trans ?_ (unit_ge hn l))
  have hg : 4 ≤ (n : ℝ)^2 := by nlinarith
  rw [pad, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    show C + 5 = C + 3 + 2 by omega, pow_add, pow_add]
  nlinarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ (n : ℝ)^C * (n : ℝ)^3 by positivity)]

/-- The coefficient from the entropy estimate fits one grid step for
every fixed polynomial horizon. This is an eventual assertion, independent
of a prior, a policy, a history and the number of live epochs. -/
theorem large_enough (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      14 * (logs n C)^3 ≤ (n : ℝ)^((1 : ℝ) / 32000000) := by
  let c : ℝ := 14 * ((C : ℝ) + 16)^3
  have hc : 0 < c := by unfold c; positivity
  have hg := (isLittleO_log_rpow_rpow_atTop (3:ℝ)
    (show (0:ℝ) < 1 / 32000000 by norm_num)).bound (inv_pos.mpr hc)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hg] with n hn h
  refine ⟨hn, ?_⟩
  have hl : 0 ≤ log n := by linarith [log_lower hn]
  have hthree : (log n)^((3:ℕ):ℝ) = (log n)^3 := rpow_natCast _ _
  norm_num only [Nat.cast_ofNat] at hthree
  rw [hthree, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  rw [logs, mul_pow, ← mul_assoc]
  exact (le_inv_mul_iff₀ hc).mp h

end
end SFM.InformationCost
