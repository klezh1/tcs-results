module

public import SFM.Discrete.ByParts

/-!
# A discrete cone with cubical sections

Away from time zero the second time difference is a nonnegative tent
function of the signed slack. The spatial Laplacian can be positive only
on the boundary, where this tent reaches its full height. Summation by
parts against one and absolute time gives the mass and first moment.
-/

@[expose] public section

namespace SFM.Discrete

open Finset

variable {ι : Type*} [Fintype ι]

private theorem cone_time_even (R : ℕ) (t : ℤ) (z : ι → ℤ) :
    timeDiff (cone R) (-t) z = timeDiff (cone R) t z := by
  have he (s : ℤ) : cone R (-s) z = cone R s z := by simp [cone]
  rw [timeDiff, timeDiff, show -t + 1 = -(t - 1) by omega,
    show -t - 1 = -(t + 1) by omega, he, he, he, add_comm]

theorem weight_neg (R : ℕ) (t : ℤ) (z : ι → ℤ) :
    weight R (-t) z = weight R t z := by
  simp only [weight, neg_eq_zero, cone_time_even]

private theorem cone_time_pos (R : ℕ) {t : ℤ} (ht : 0 < t) (z : ι → ℤ) :
    timeDiff (cone R) t z =
      (max 0 ((speed ι : ℤ) - |(R : ℤ) - (speed ι : ℤ) * |t| - (radius z : ℤ)|) : ℤ) := by
  unfold timeDiff cone
  rw [abs_of_pos ht, abs_of_pos (show 0 < t + 1 by omega),
    abs_of_nonneg (show 0 ≤ t - 1 by omega), mul_add, mul_sub, mul_one]
  norm_cast
  rw [abs_eq_max_neg]
  omega

/-- The time weight as a function of the distance from the boundary. -/
theorem weight_eq (R : ℕ) {t : ℤ} (ht : t ≠ 0) (z : ι → ℤ) :
    weight R t z =
      (max 0 ((speed ι : ℤ) - |(R : ℤ) - (speed ι : ℤ) * |t| - (radius z : ℤ)|) : ℤ) := by
  rw [weight, ite_eq_right ht]
  rcases lt_or_gt_of_ne ht with h | h
  · rw [← cone_time_even, cone_time_pos R (neg_pos.mpr h), abs_neg]
  · exact cone_time_pos R h z

theorem weight_nonneg (R : ℕ) (t : ℤ) (z : ι → ℤ) : 0 ≤ weight R t z := by
  by_cases h : t = 0
  · simp [weight, h]
  rw [weight_eq R h]
  exact Int.cast_nonneg (le_max_left _ _)

private theorem cone_time_zero (R : ℕ) (z : ι → ℤ) :
    -(2 * (speed ι : ℝ)) ≤ timeDiff (cone R) 0 z := by
  simp only [timeDiff, cone, zero_add, zero_sub, abs_neg, abs_one, abs_zero, mul_one, mul_zero]
  norm_cast
  simp only [Int.subNatNat_eq_coe]
  omega

variable [Nonempty ι]

/-- The missing time-zero value is exactly the mass of the positive weights. -/
theorem weight_mass_eq (R : ℕ) (z : ι → ℤ) :
    ∑ t ∈ span R, weight R t z = -timeDiff (cone R) 0 z := by
  have hz : (∑ t ∈ span R, timeDiff (cone R) t z) = 0 := by
    simpa only [one_add_one_eq_two, mul_one, sub_self, mul_zero, sum_const_zero]
      using (cone_time_by_parts R z (fun _ => 1)).symm
  have hmem : (0 : ℤ) ∈ span R := by simp [mem_span]
  calc
    _ = ∑ t ∈ span R, (timeDiff (cone R) t z -
          if t = 0 then timeDiff (cone R) t z else 0) := by
      refine sum_congr rfl fun t _ => ?_
      by_cases h : t = 0 <;> simp [weight, h]
    _ = _ := by rw [sum_sub_distrib, hz, sum_ite_eq', ite_eq_left hmem, zero_sub]

theorem weight_mass (R : ℕ) (z : ι → ℤ) :
    ∑ t ∈ span R, weight R t z ≤ 2 * (speed ι : ℝ) := by
  rw [weight_mass_eq]
  linarith only [cone_time_zero R z]

/-- The second difference of absolute time is twice the point mass at zero. -/
theorem weight_moment (R : ℕ) (z : ι → ℤ) :
    ∑ t ∈ span R, weight R t z * |(t : ℝ)| = 2 * cone R 0 z := by
  have hdiff (t : ℤ) :
      |((t + 1 : ℤ) : ℝ)| + |((t - 1 : ℤ) : ℝ)| - 2 * |(t : ℝ)| =
        if t = 0 then 2 else 0 := by
    split <;> norm_cast <;> simp only [abs_eq_max_neg] <;> omega
  calc
    _ = ∑ t ∈ span R, timeDiff (cone R) t z * |(t : ℝ)| := by
      refine sum_congr rfl fun t _ => ?_
      by_cases h : t = 0 <;> simp [weight, h]
    _ = _ := by
      rw [← cone_time_by_parts R z (fun t => |(t : ℝ)|)]
      simp only [hdiff, mul_ite, mul_zero, sum_ite_eq']
      simp [mem_span, mul_comm]

variable [DecidableEq ι]

/- Evaluate both neighbors at a coordinate attaining the old maximum.
Each new radius drops by at most one and their average cannot drop. -/
private theorem radius_neighbors (z : ι → ℤ) (a : ι) :
    radius z ≤ radius (z + unitVec a) + 1 ∧
    radius z ≤ radius (z - unitVec a) + 1 ∧
    2 * radius z ≤ radius (z + unitVec a) + radius (z - unitVec a) := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup univ univ_nonempty (fun j => (z j).natAbs)
  rw [show radius z = (z j).natAbs from hj]
  have hp := le_radius (z + unitVec a) j
  have hm := le_radius (z - unitVec a) j
  have hu : 0 ≤ unitVec a j ∧ unitVec a j ≤ 1 := by
    unfold unitVec
    split <;> decide
  simp only [Pi.add_apply, Pi.sub_apply] at hp hm
  omega

private theorem cone_spatial (R : ℕ) (t : ℤ) (z : ι → ℤ) :
    laplace (cone R) t z ≤
      if (R : ℤ) - (speed ι : ℤ) * |t| - (radius z : ℤ) = 0
      then (Fintype.card ι : ℝ) else 0 := by
  have h (a : ι) : central (cone R t) z (unitVec a) ≤
      if (R : ℤ) - (speed ι : ℤ) * |t| - (radius z : ℤ) = 0 then 1 else 0 := by
    obtain ⟨hp, hm, hs⟩ := radius_neighbors z a
    unfold central cone
    split <;> norm_cast <;> omega
  have hs := sum_le_sum (s := univ) (fun a _ => h a)
  split <;> rename_i he <;> simpa [laplace, he] using hs

/-- At nonzero time the spatial Laplacian consumes at most a quarter of the weight. -/
theorem cone_compare (R : ℕ) {t : ℤ} (ht : t ≠ 0) (z : ι → ℤ) :
    4 * laplace (cone R) t z ≤ weight R t z := by
  have hs := cone_spatial R t z
  split at hs
  · rename_i h
    rw [weight_eq R ht, h]
    simpa [speed] using mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 4 by norm_num)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hs).trans (weight_nonneg R t z)

/-- Simultaneous bounds on the two terms at the middle slice. -/
theorem cone_zero (R : ℕ) (z : ι → ℤ) :
    -(2 * (speed ι : ℝ)) ≤ timeDiff (cone R) 0 z ∧
      laplace (cone R) 0 z ≤ (Fintype.card ι : ℝ) := by
  refine ⟨cone_time_zero R z, (cone_spatial R 0 z).trans ?_⟩
  split <;> simp

end SFM.Discrete
