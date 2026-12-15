module

public import SFM.RelativeGainAffineDepth

/-!
# One query bound for every finite ground set

The asymptotic result supplies a leading constant of one and a ceiling
once the dimension is large enough. A larger universal constant gives
a bound without additive error in every dimension, including zero.
-/

@[expose] public section
namespace SFM.ValueTree.Affine
open Finset
noncomputable section

theorem all_sizes {r : ℝ} (hr : 0 ≤ r)
    (large : ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α],
      N ≤ Fintype.card α → Solves α ⌈(Fintype.card α : ℝ)^r⌉₊) :
    ∃ C : ℕ, 0 < C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α],
      Solves α ⌊(C:ℝ) * (Fintype.card α : ℝ)^r⌋₊ := by
  obtain ⟨N,hN⟩ := large
  let C := 2 + (N+1) * (N^2+1)
  have hc : 2 ≤ C := Nat.le_add_right _ _
  refine ⟨C,(by omega),?_⟩
  intro α _ _
  by_cases he : Fintype.card α = 0
  · exact empty_ground he
  have hn : 1 ≤ (Fintype.card α:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
  have hx : 1 ≤ (Fintype.card α:ℝ)^r := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn hr
  rcases le_total N (Fintype.card α) with hs|hs
  · refine (hN α hs).mono (Nat.le_floor ?_)
    have h₂ : (2:ℝ) ≤ C := by exact_mod_cast hc
    exact (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans
      (le_trans (by linarith only [hx] : (Fintype.card α:ℝ)^r + 1 ≤ 2*(Fintype.card α:ℝ)^r)
        (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans hx)))
  · have hsmall : (Fintype.card α+1) * (Fintype.card α^2+1) ≤ C :=
      (Nat.mul_le_mul (Nat.succ_le_succ hs)
        (Nat.succ_le_succ (Nat.pow_le_pow_left hs 2))).trans (Nat.le_add_left _ _)
    exact (cubic α).mono (hsmall.trans (Nat.le_floor
      (le_mul_of_one_le_right (Nat.cast_nonneg C) hx)))

theorem uniform_bound
    (large : ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      Solves α ⌈(Fintype.card α:ℝ)^((2:ℝ) - 1/1000000)⌉₊) :
    ∃ C : ℕ, 0 < C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α],
      Solves α ⌊(C:ℝ) * (Fintype.card α:ℝ)^((2:ℝ) - 1/1000000)⌋₊ :=
  all_sizes (by norm_num) large

end
end SFM.ValueTree.Affine
