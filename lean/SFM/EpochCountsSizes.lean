module
public import SFM.EpochCountsAccounts

/-!
# The overhead of the clock families is subpolynomial

We give an eventual size bound uniform in the observation tree. The
constant counts the two fixed bits as well as the natural dyadic levels
down to an inverse cubic.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

open Filter

theorem clock_large (n : ℕ) : 8 ≤ matchingFactor n := by
  have h := clockExponent_pos (n+2)
  rw [matchingFactor, clockFactor, ← pow_mul]
  exact (show (8:ℕ) ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem levels_small (n : ℕ) :
    Nat.log 2 (n^3) + 8 ≤ matchingFactor n := by
  let c := clockExponent (n+2)
  have hc : 1 ≤ c := clockExponent_pos _
  have hm : n ≤ 2^(c^2) := (Nat.le_add_right _ _).trans (clockExponent_suffices _)
  have hlog : Nat.log 2 (n^3) ≤ c^2 * 3 := by
    have hh := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left hm 3)
    rwa [← pow_mul, Nat.log_pow (by decide : 1 < 2)] at hh
  have hp := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le 2
  calc
    _ ≤ 16 * (2 ^ c)^2 := by
      have hg : 1 ≤ (2 ^ c)^2 := Nat.one_le_pow 2 (2 ^ c) (Nat.one_le_pow c 2 (by decide))
      omega
    _ = 2^(4 + c*2) := by rw [pow_add, pow_mul]; norm_num
    _ ≤ 2^(38 * c * 3) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul]; rfl

/-- State the large-n condition with a variable exponent so this proof
never evaluates the enormous natural cutoff. -/
theorem power_small (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, matchingFactor n ^ k < n := by
  filter_upwards [eventually_gt_atTop (2 ^ ((38 * (3 * (k * 2)) + 1) ^ 2) : ℕ)] with n hn
  exact matchingFactor_small k n hn

theorem large_enough :
    ∀ᶠ n : ℕ in atTop, (matchingFactor n : ℝ)^4 ≤ (n : ℝ)^((1:ℝ) / 32000000) := by
  filter_upwards [power_small (4 * 32000000)] with n hn
  by_contra! h
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) h.le 32000000
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), ← pow_mul] at hh
  have he : (1:ℝ) / 32000000 * ((32000000:ℕ):ℝ) = 1 := by norm_num
  rw [he, Real.rpow_one] at hh
  exact hn.not_ge (by exact_mod_cast hh)

theorem sizes {s : Scale} {n : ℕ} {L R : Type*} [Fintype L] [Fintype R]
    (hs : s.n = (n:ℝ)) (hL : Fintype.card L = n + 2)
    (hR : Fintype.card R ≤ Nat.log 2 (n^3) + 8)
    (hm : (matchingFactor n : ℝ)^4 ≤ (n : ℝ)^((1:ℝ)/32000000)) :
    Sizes s n L R := by
  have hn : 1 ≤ n := by exact_mod_cast s.one_le.trans_eq hs
  have hR' : (Fintype.card R : ℝ) ≤ matchingFactor n := by
    exact_mod_cast hR.trans (levels_small n)
  have hh : (8:ℝ) ≤ matchingFactor n := by exact_mod_cast clock_large n
  have hp : 1 ≤ (matchingFactor n : ℝ) := by linarith only [hh]
  have hg : (matchingFactor n : ℝ)^4 ≤ s.p 1 := by rw [Scale.p, hs, Int.cast_one]; exact hm
  have h₁ : (matchingFactor n : ℝ) ≤ s.p 1 :=
    (le_self_pow₀ hp (by decide : (4:ℕ) ≠ 0)).trans hg
  have h₂ : 2 * (Fintype.card R : ℝ)^2 ≤ (matchingFactor n : ℝ)^3 := by
    rw [pow_succ' (matchingFactor n : ℝ) 2]
    exact mul_le_mul (by linarith only [hh] : (2:ℝ) ≤ matchingFactor n)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hR' 2) (sq_nonneg _) (Nat.cast_nonneg _)
  have h₃ : 2 * (Fintype.card R : ℝ)^2 * matchingFactor n ≤ s.p 1 / 4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    refine le_trans ?_ hg
    calc
      _ = 8 * (Fintype.card R : ℝ)^2 * matchingFactor n := by ring
      _ ≤ (matchingFactor n : ℝ) * (matchingFactor n : ℝ)^2 * matchingFactor n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hh (pow_le_pow_left₀ (Nat.cast_nonneg _) hR' 2)
            (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  exact ⟨hn, hs, hL, h₁, h₂.trans ((pow_le_pow_right₀ hp (by decide)).trans hg), h₃⟩

end
end SFM.EpochCounts
