module

public import SFM.Discrete.Cone

/-!
The upper estimate for the cone-weighted sum. The factor four in the
comparison of the two differences pays for the factor two lost on the
larger averaging cube. At time zero the cone contributes a single error
term on each time line.
-/

@[expose] public section

namespace SFM.Discrete

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem off_zero_upper (R : ℕ) {t : ℤ} (ht : t ≠ 0) (z : ι → ℤ)
    {F G H ε : ℝ} (hG : 0 ≤ G) (hlo : H - ε ≤ F) (hhi : G ≤ 2 * (H + ε)) :
    weight R t z * H ≤
      2 * (timeDiff (cone R) t z * F - laplace (cone R) t z * G) +
        weight R t z * (3 * ε) := by
  have hw := weight_nonneg R t z
  rw [show timeDiff (cone R) t z = weight R t z by simp [weight, ht]]
  linarith only [mul_le_mul_of_nonneg_right (cone_compare R ht z) hG,
    mul_le_mul_of_nonneg_left hlo hw, mul_le_mul_of_nonneg_left hhi hw]

private theorem at_zero_upper (R : ℕ) (z : ι → ℤ) {F G H ε B : ℝ}
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hhi : F ≤ H + ε) (hpad : G ≤ 2 * (H + ε)) (hzero : H ≤ B) :
    0 ≤ 2 * (timeDiff (cone R) 0 z * F - laplace (cone R) 0 z * G) +
      6 * (speed ι : ℝ) * (B + ε) := by
  obtain ⟨ht, hl⟩ := cone_zero R z
  have hv : 0 ≤ (speed ι : ℝ) := Nat.cast_nonneg _
  have hl' : 4 * laplace (cone R) 0 z ≤ (speed ι : ℝ) := by
    simpa [speed] using mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 4 by norm_num)
  have hH := add_le_add_left hzero ε
  have hG' : G ≤ 2 * (B + ε) :=
    hpad.trans (mul_le_mul_of_nonneg_left hH (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right ht hF, mul_le_mul_of_nonneg_right hl' hG,
    mul_le_mul_of_nonneg_left (hhi.trans hH) hv, mul_le_mul_of_nonneg_left hG' hv,
    mul_nonneg hv (add_nonneg hB hε)]

/-- Sum the difference comparison over the time lines and the spatial cube.
Only the values of `H` at time zero need a uniform upper bound. -/
theorem integrated_upper (R : ℕ) (F G H : ℤ → (ι → ℤ) → ℝ)
    {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hd : ∀ t z, timeDiff F t z ≤ laplace G t z)
    (hFG : ∀ t z, 0 ≤ F t z ∧ 0 ≤ G t z ∧ H t z - ε ≤ F t z ∧
      F t z ≤ H t z + ε ∧ G t z ≤ 2 * (H t z + ε))
    (hzero : ∀ z ∈ cube ι R, H 0 z ≤ B) :
    ∑ z ∈ cube ι R, ∑ t ∈ span R, weight R t z * H t z ≤
      ((cube ι R).card : ℝ) * (2 * (speed ι : ℝ)) * (3 * B + 6 * ε) := by
  have hline (z : ι → ℤ) (hz : z ∈ cube ι R) :
      ∑ t ∈ span R, weight R t z * H t z ≤
        2 * ∑ t ∈ span R,
          (timeDiff (cone R) t z * F t z - laplace (cone R) t z * G t z) +
        (2 * (speed ι : ℝ)) * (3 * B + 6 * ε) := by
    have hpoint (t : ℤ) (_ht : t ∈ span R) :
        weight R t z * H t z ≤
          2 * (timeDiff (cone R) t z * F t z - laplace (cone R) t z * G t z) +
            weight R t z * (3 * ε) + if t = 0 then 6 * (speed ι : ℝ) * (B + ε) else 0 := by
      obtain ⟨hF, hG, hlo, hhi, hpad⟩ := hFG t z
      by_cases ht : t = 0
      · subst t
        simp only [weight, ite_true, zero_mul, add_zero]
        exact at_zero_upper R z hε hB hF hG hhi hpad (hzero z hz)
      · rw [ite_eq_right ht, add_zero]
        exact off_zero_upper R ht z hG hlo hpad
    refine (sum_le_sum hpoint).trans ?_
    have hmem : (0 : ℤ) ∈ span R := by simp [mem_span]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq', ite_eq_left hmem]
    have he : 0 ≤ 3 * ε := mul_nonneg (by norm_num) hε
    linarith only [mul_le_mul_of_nonneg_right (weight_mass R z) he]
  refine (sum_le_sum hline).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith only [sum_by_parts R F G hd]

end SFM.Discrete
