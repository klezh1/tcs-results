module

public import Precision.Det.Main
public import Precision.Det.Scalar
public import Precision.Det.Spectral

/-!
# Determinant bounds from the total number of ones

For each real r ≥ 3, `log_det_real` gives an affine bound in the number
of ones, with positive slope `alpha r`. The intercept is chosen to give
the projective-plane determinant rate at density r. The input matrix
need only be binary and nonsingular. Row and column degrees may vary.

Theorem `log_det_sparse` states the integer-matrix version with an
explicit count e of the ones. The stronger `log_det_irregular` subtracts
a penalty for each incidence on an irregular row or column.
-/

@[expose] public section
namespace Precision.Det
open Finset
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}

/-- Sum of squared deviations of the capped multipliers, weighted by degree. -/
def deviation (A : Matrix ι ι ℝ) (r : ℝ) : ℝ :=
  ∑ i, degree A i * (cap r (invDegree A r i) - 1)^2

/-- Number of ones in rows whose degree differs from the target. -/
def irregular (A : Matrix ι ι ℝ) (r : ℕ) : ℕ :=
  ∑ i, if valence A i = r then 0 else valence A i

variable [DecidableEq ι]

theorem log_det_residual (ha : Binary A) (hne : A.det ≠ 0) (r : ℝ) (hr : 3 ≤ r) :
    Real.log |A.det| ≤ bound r (Fintype.card ι) (ones A) + residual A r / (2*r) :=
  assemble ha hne hr fun N hN hb => spectral_bound N r hr hN hb

/-- A penalty term valid at any real density at least three. -/
theorem log_det_quantitative (ha : Binary A) (hne : A.det ≠ 0) (r : ℝ) (hr : 3 ≤ r) :
    Real.log |A.det| ≤ bound r (Fintype.card ι) (ones A) -
      (223 / (120000*r*t r)) * (deviation A r + deviation Aᵀ r) := by
  have ht : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hs : residual A r ≤ -(223 / (60000*t r)) * (deviation A r + deviation Aᵀ r) := by
    have hm := total_mono ha fun i j => scalar_quantitative r hr
      (invDegree A r i) (invDegree Aᵀ r j)
      (inverse_pos ha hne hr i) (inverse_pos ha.transpose ht hr j)
    rw [total_mul, total_add, total_row, total_col] at hm
    exact hm
  have hr0 : 0 < r := by linarith
  have ht0 := t_pos hr
  refine (log_det_residual ha hne r hr).trans ?_
  rw [sub_eq_add_neg]
  apply add_le_add_right
  refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 2*r)).trans_eq ?_
  field_simp
  ring

/-- The affine density bound for arbitrary nonsingular binary matrices.
The number of ones can be either above or below the target. -/
theorem log_det_real (ha : Binary A) (hne : A.det ≠ 0) (r : ℝ) (hr : 3 ≤ r) :
    Real.log |A.det| ≤ bound r (Fintype.card ι) (ones A) := by
  have ht : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hs : residual A r ≤ 0 := by
    apply total_nonpos ha
    exact fun i j => scalar_le_real r hr _ _
      (inverse_pos ha hne hr i) (inverse_pos ha.transpose ht hr j)
  exact (log_det_residual ha hne r hr).trans
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (by linarith)))

theorem deviation_lower (ha : Binary A) (hne : A.det ≠ 0) (r : ℕ) (hr : 3 ≤ r) :
    (irregular A r : ℝ) * (1 / ((r : ℝ) + 1))^2 ≤ deviation A r := by
  unfold irregular deviation invDegree
  rw [Nat.cast_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hd : 0 < valence A i := by
    have hp := degree_pos ha hne i
    rw [ha.degree_eq] at hp
    exact_mod_cast hp
  rw [ha.degree_eq]
  by_cases h : valence A i = r
  · rw [ite_eq_left h, Nat.cast_zero, zero_mul]
    positivity
  · rw [ite_eq_right h]
    exact mul_le_mul_of_nonneg_left (cap_sq_irregular hr hd h) (by positivity)

/-- For integer r each one in an irregular row pays a fixed penalty,
and each one in an irregular column pays the same penalty again. -/
theorem log_det_irregular (ha : Binary A) (hne : A.det ≠ 0) (r : ℕ) (hr : 3 ≤ r) :
    Real.log |A.det| ≤ bound r (Fintype.card ι) (ones A) -
      (223 / (120000 * (r : ℝ) * t r * ((r : ℝ)+1)^2)) *
        ((irregular A r : ℝ) + irregular Aᵀ r) := by
  have hr' : 3 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have ht0 := t_pos hr'
  have ht : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hs := add_le_add (deviation_lower ha hne r hr)
    (deviation_lower ha.transpose ht r hr)
  refine (log_det_quantitative ha hne r hr').trans ?_
  apply sub_le_sub_left
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 223/(120000*r*t r)))
  apply le_of_eq
  field_simp

/-- Explicit integer version with n = card ι. There are no degree
hypotheses, and e need not equal rn. -/
theorem log_det_sparse (M : Matrix ι ι ℤ)
    (ha : ∀ i j, M i j = 0 ∨ M i j = 1) (hne : M.det ≠ 0)
    (r e : ℕ) (hr : 3 ≤ r) (he : ∑ i, (univ.filter fun j => M i j = 1).card = e) :
    Real.log |(M.det : ℝ)| ≤
      (Fintype.card ι : ℝ) / (2 * v r) * ((v r - 1)*Real.log (t r) + Real.log (R r)) +
      alpha r * ((e : ℝ) - (r : ℝ)*Fintype.card ι) := by
  let N : Matrix ι ι ℝ := M.map fun z => (z : ℝ)
  have hN : N.det = (M.det : ℝ) := (Int.cast_det M).symm
  have hn : N.det ≠ 0 := by rw [hN]; exact_mod_cast hne
  have hb : Binary N := by
    intro i j
    rcases ha i j with h | h <;> simp [N, h]
  have ho : ones N = e := by
    simpa [N, ones, valence] using he
  have hs := log_det_real hb hn r (by exact_mod_cast hr)
  rw [hN, ho] at hs
  exact hs

end
end Precision.Det
