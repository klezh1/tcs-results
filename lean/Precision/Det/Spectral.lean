module

public import Precision.Det.Hermite
public import Mathlib.Analysis.Matrix.Spectrum

/-!
Apply the scalar Hermite bound to the Gram matrix. The only norm
hypothesis is an inequality on the columns of the given real matrix.
Both moments on the right are explicit sums of entries.
-/

@[expose] public section
namespace Precision.Det
open Matrix Finset
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Row Gram matrices over the reals are Hermitian. -/
theorem gram_hermitian (M : Matrix ι ι ℝ) : (M * Mᵀ).IsHermitian := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M]
  exact Matrix.isHermitian_mul_conjTranspose_self M

private theorem gram_trace (M : Matrix ι ι ℝ) :
    (M * Mᵀ).trace = ∑ i, ∑ j, (M i j)^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private theorem gram_trace_sq [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ((M * Mᵀ)^2).trace = ∑ i, ∑ k, (∑ j, M i j * M k j)^2 := by
  have h := gram_trace (M * Mᵀ)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at h
  rw [sq, h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

private theorem trace_sq_eigenvalues [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A^2).trace = ∑ i, (hA.eigenvalues i)^2 := by
  conv_lhs =>
    rw [hA.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal]
  simp

private theorem gram_rayleigh (M : Matrix ι ι ℝ) (z : ι → ℝ) (d : ℝ)
    (he : (M * Mᵀ) *ᵥ z = d • z) :
    (∑ j, (∑ i, M i j * z i)^2) = d * ∑ i, (z i)^2 := by
  calc
    _ = dotProduct (Mᵀ *ᵥ z) (Mᵀ *ᵥ z) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sq]
    _ = dotProduct z ((M * Mᵀ) *ᵥ z) := by
      conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      rw [Matrix.mulVec_transpose]
    _ = _ := by
      rw [he, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, sq]

variable [DecidableEq ι]

private theorem gram_eigen_interval (M : Matrix ι ι ℝ) (hG : (M * Mᵀ).IsHermitian)
    (b : ℝ) (hb : ∀ z : ι → ℝ, (∑ j, (∑ i, M i j * z i)^2) ≤ b * ∑ i, (z i)^2)
    (k : ι) : 0 ≤ hG.eigenvalues k ∧ hG.eigenvalues k ≤ b := by
  let z : ι → ℝ := ⇑(hG.eigenvectorBasis k)
  have hz : z ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hG.eigenvectorBasis.orthonormal.ne_zero k)
  have hp : 0 < ∑ i, (z i)^2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro h
    apply hz
    exact funext fun i => (Finset.sum_sq_eq_zero_iff univ z).mp h.symm i (mem_univ i)
  have he := gram_rayleigh M z (hG.eigenvalues k) (hG.mulVec_eigenvectorBasis k)
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [zero_mul, ← he]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact (mul_le_mul_iff_left₀ hp).mp (he.symm.trans_le (hb z))

/-- Sharp form of the log determinant bound. Equality means that each
eigenvalue is a contact point of the scalar majorant. -/
theorem spectral_bound_sharp (M : Matrix ι ι ℝ) (r : ℝ) (hr : 3 ≤ r)
    (hM : M.det ≠ 0)
    (hb : ∀ z : ι → ℝ, (∑ j, (∑ i, M i j * z i)^2) ≤ R r * ∑ i, (z i)^2)
    (hG : (M * Mᵀ).IsHermitian) :
    2 * Real.log |M.det| ≤ (Fintype.card ι : ℝ) * h₀ r
      + h₁ r * (∑ i, ∑ j, (M i j)^2)
      - gamma r * (∑ i, ∑ k, (∑ j, M i j * M k j)^2) ∧
    (2 * Real.log |M.det| = (Fintype.card ι : ℝ) * h₀ r
      + h₁ r * (∑ i, ∑ j, (M i j)^2)
      - gamma r * (∑ i, ∑ k, (∑ j, M i j * M k j)^2) ↔
      ∀ i, hG.eigenvalues i = t r ∨ hG.eigenvalues i = R r) := by
  have hprod : (∏ i, hG.eigenvalues i) = M.det * M.det := by
    calc
      _ = (M * Mᵀ).det := by simpa using hG.det_eq_prod_eigenvalues.symm
      _ = _ := by rw [Matrix.det_mul, Matrix.det_transpose]
  have hn : ∀ i ∈ univ, hG.eigenvalues i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mp
    rw [hprod]
    exact mul_ne_zero hM hM
  have hl : 2 * Real.log |M.det| = ∑ i, Real.log (hG.eigenvalues i) := by
    rw [← Real.log_prod hn, hprod, Real.log_mul hM hM, Real.log_abs, two_mul]
  have ht : (∑ i, hG.eigenvalues i) = ∑ i, ∑ j, (M i j)^2 := by
    exact Eq.trans (by simpa using hG.trace_eq_sum_eigenvalues.symm) (gram_trace M)
  have ht2 := (trace_sq_eigenvalues hG).symm.trans (gram_trace_sq M)
  let f (i : ι) := h₀ r + h₁ r * hG.eigenvalues i - gamma r * (hG.eigenvalues i)^2
  have hsum : (∑ i, f i) = (Fintype.card ι : ℝ) * h₀ r
      + h₁ r * (∑ i, ∑ j, (M i j)^2)
      - gamma r * (∑ i, ∑ k, (∑ j, M i j * M k j)^2) := by
    unfold f
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ht, ht2, Finset.sum_const, card_univ, nsmul_eq_mul]
  have hpoint (i : ι) :
      Real.log (hG.eigenvalues i) ≤ f i ∧
      (Real.log (hG.eigenvalues i) = f i ↔
        hG.eigenvalues i = t r ∨ hG.eigenvalues i = R r) := by
    have hi := gram_eigen_interval M hG (R r) hb i
    exact hermite_envelope hr (lt_of_le_of_ne hi.1 (hn i (mem_univ i)).symm) hi.2
  rw [hl, ← hsum]
  refine ⟨Finset.sum_le_sum fun i _ => (hpoint i).1, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => (hpoint i).1)]
  exact ⟨fun h i => (hpoint i).2.mp (h i (mem_univ i)),
    fun h i _ => (hpoint i).2.mpr (h i)⟩

/-- Log determinant bound from the first two moments of the row Gram matrix. -/
theorem spectral_bound (M : Matrix ι ι ℝ) (r : ℝ) (hr : 3 ≤ r) (hM : M.det ≠ 0)
    (hb : ∀ z : ι → ℝ, (∑ j, (∑ i, M i j * z i)^2) ≤ R r * ∑ i, (z i)^2) :
    2 * Real.log |M.det| ≤ (Fintype.card ι : ℝ) * h₀ r
      + h₁ r * (∑ i, ∑ j, (M i j)^2)
      - gamma r * (∑ i, ∑ k, (∑ j, M i j * M k j)^2) :=
  (spectral_bound_sharp M r hr hM hb (gram_hermitian M)).1

end
end Precision.Det
