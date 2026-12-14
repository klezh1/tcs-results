module

public import Precision.Det

/-!
# The equality condition for the spectral bound

A real Hermitian matrix has eigenvalues in a prescribed pair exactly
when its shift by the first root squares to the gap times that shift.
For a row Gram matrix this gives a criterion without eigenvectors.
-/

@[expose] public section
namespace Precision.Plane
open Precision.Det Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A quadratic identity characterizes a spectrum supported on two points.
The roots need not be distinct. -/
theorem shifted_square_iff {G : Matrix ι ι ℝ} (hG : G.IsHermitian) (a b : ℝ) :
    (G - a • (1 : Matrix ι ι ℝ))^2 = (b - a) • (G - a • (1 : Matrix ι ι ℝ)) ↔
      ∀ i, hG.eigenvalues i = a ∨ hG.eigenvalues i = b := by
  let T := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hG.eigenvectorUnitary
  let d (i : ι) := hG.eigenvalues i - a
  have hD : diagonal d = diagonal hG.eigenvalues - a • (1 : Matrix ι ι ℝ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    simp only [d, Pi.smul_apply, smul_eq_mul, mul_one]
  have hT : T (diagonal d) = G - a • (1 : Matrix ι ι ℝ) := by
    rw [hD, map_sub, map_smul, map_one]
    have he : T (diagonal hG.eigenvalues) = G := by
      simpa [T] using hG.spectral_theorem.symm
    rw [he]
  have hinj : Function.Injective T := T.injective
  rw [← hT, ← map_pow, ← map_smul, hinj.eq_iff, Matrix.diagonal_pow,
    ← Matrix.diagonal_smul, Matrix.diagonal_injective.eq_iff, funext_iff]
  apply forall_congr'
  intro i
  simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, d]
  rw [← sub_eq_zero, show (hG.eigenvalues i - a)^2 - (b - a) * (hG.eigenvalues i - a)
    = (hG.eigenvalues i - a) * (hG.eigenvalues i - b) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Equality in the two-moment bound is a scaled idempotence identity
for the shifted row Gram matrix. -/
theorem spectral_eq_iff (M : Matrix ι ι ℝ) (r : ℝ) (hr : 3 ≤ r) (hM : M.det ≠ 0)
    (hb : ∀ z : ι → ℝ, (∑ j, (∑ i, M i j * z i)^2) ≤ R r * ∑ i, (z i)^2) :
    (2 * Real.log |M.det| = (Fintype.card ι : ℝ) * h₀ r
      + h₁ r * energy M - gamma r * fourth M) ↔
    (M * Mᵀ - t r • (1 : Matrix ι ι ℝ))^2 =
      v r • (M * Mᵀ - t r • (1 : Matrix ι ι ℝ)) := by
  have hG := gram_hermitian M
  exact (spectral_bound_sharp M r hr hM hb hG).2.trans
    (shifted_square_iff hG (t r) (R r)).symm

end
end Precision.Plane
