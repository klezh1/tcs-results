module
public import SFM.SparseProgramRate

/-!
# Sparse funding at the common catalog scale

The comparison spends twelve row budgets. The auxiliary and fresh
fields together cost at most three times the total integral. Both
factors fit in the same scale as the primary bookings.
-/

@[expose] public section
namespace SFM.InformationCost
open Budget
noncomputable section
variable {s : Scale} {n m : ℕ}

theorem sparse_budget_factor (hm : m ≤ overhead n ^ 16) :
    (12 * sparseRate n) * (3 * (4 + 2 * (m:ℝ))) ≤ (overhead n:ℝ)^256 := by
  have h₁ : (2:ℝ)^20 ≤ (overhead n:ℝ) := by exact_mod_cast overhead_min n
  have h₂ : (m:ℝ) ≤ (overhead n:ℝ)^16 := by exact_mod_cast hm
  have h₃ := overhead_real n
  have h₄ : 4 + 2 * (m:ℝ) ≤ (overhead n:ℝ)^17 := by
    rw [pow_succ' _ 16]
    have hc : (6:ℝ) ≤ overhead n := (show (6:ℝ) ≤ 2^20 by norm_num).trans h₁
    exact le_trans (by linarith only [h₂,one_le_pow₀ h₃ (n:=16)] :
      4+2*(m:ℝ) ≤ 6*(overhead n:ℝ)^16)
      (mul_le_mul_of_nonneg_right hc (by positivity))
  have h₅ : (36:ℝ) * 2^52 ≤ (overhead n:ℝ)^3 :=
    le_trans (by norm_num : (36:ℝ)*2^52 ≤ ((2:ℝ)^20)^3)
      (pow_le_pow_left₀ (by positivity) h₁ _)
  calc
    _ = 36 * 2^52 * ((overhead n : ℝ)^7)^14 * (4 + 2*(m:ℝ)) := by
      rw [sparseRate]
      ring
    _ ≤ (overhead n : ℝ)^3 * ((overhead n : ℝ)^7)^14 * (overhead n:ℝ)^17 := by
      gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact pow_le_pow_right₀ h₃ (by decide)

theorem subdivision_square {b : ℕ} (hs : Sparse.Subdivision s b) :
    0 < (b:ℝ)^2 ∧ (b:ℝ)^2 ≤ s.p 199 := by
  have hb : (b:ℝ) ≤ s.p 1 := hs.upper
  refine ⟨pow_pos (Nat.cast_pos.mpr hs.positive) 2,
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hb _).trans ?_⟩
  rw [sq,s.mul]
  exact s.mono (by decide)

end
end SFM.InformationCost

