module

public import Precision.Plane.Basic
public import Precision.Plane.Spectral

/-!
# Consequences of equality in the affine bound

The exact residual sum is nonpositive entry by entry. At equality it
vanishes. Every row and column contains a one, so strictness in the
scalar estimate forces all degrees to equal the target.
-/

@[expose] public section
namespace Precision.Plane
open Finset Precision.Det
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {r : ℝ}

section Nonsingular

variable [DecidableEq ι]

theorem regular_of_eq (ha : Binary A) (hne : A.det ≠ 0) (hr : 3 ≤ r)
    (he : Real.log |A.det| = bound r (Fintype.card ι) (ones A)) : Regular A r := by
  have ht : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let p := fun i j => P r (invDegree A r i) (invDegree Aᵀ r j)
  have hp (i j : ι) : A i j * p i j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ha.nonneg i j) (scalar_le_real r hr _ _
      (inverse_pos ha hne hr i) (inverse_pos ha.transpose ht hr j))
  have hs (i : ι) : ∑ j, A i j * p i j ≤ 0 := sum_nonpos fun j _ => hp i j
  have hz : ∑ i, ∑ j, A i j * p i j = 0 := by
    apply le_antisymm (sum_nonpos fun i _ => hs i)
    change 0 ≤ residual A r
    have h := log_det_residual ha hne r hr
    rw [he] at h
    by_contra! hn
    have hneg := div_neg_of_neg_of_pos hn (show 0 < 2*r by linarith)
    linarith
  have hrow := (sum_eq_zero_iff_of_nonpos (fun i _ => hs i)).mp hz
  have hcell (i j : ι) (haij : A i j ≠ 0) :
      invDegree A r i = 1 ∧ invDegree Aᵀ r j = 1 := by
    have hc := (sum_eq_zero_iff_of_nonpos (fun k _ => hp i k)).mp (hrow i (mem_univ i))
    exact (scalar_eq_zero_iff hr (inverse_pos ha hne hr i)
      (inverse_pos ha.transpose ht hr j)).mp ((mul_eq_zero.mp (hc j (mem_univ j))).resolve_left haij)
  constructor
  · intro i
    obtain ⟨j, hj⟩ : ∃ j, A i j ≠ 0 := by
      by_contra! hn
      exact hne (Matrix.det_eq_zero_of_row_eq_zero i hn)
    have hd := degree_inv ha hne r i
    rwa [(hcell i j hj).1, mul_one] at hd
  · intro j
    obtain ⟨i, hi⟩ : ∃ i, A i j ≠ 0 := by
      by_contra! hn
      exact hne (Matrix.det_eq_zero_of_column_eq_zero j hn)
    have hd := degree_inv ha.transpose ht r j
    rwa [(hcell i j hi).2, mul_one] at hd

/-- The two allowed Gram eigenvalues are positive. -/
theorem det_ne_of_gram (hr : 3 ≤ r) (hg : Gram A r) : A.det ≠ 0 := by
  have hG := gram_hermitian A
  have he := (shifted_square_iff hG (t r) (R r)).mp hg
  have hp : (∏ i, hG.eigenvalues i) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    rcases he i with hi | hi
    · rw [hi]
      exact (t_pos hr).ne'
    · rw [hi]
      exact (R_pos hr).ne'
  have hd : (A * Aᵀ).det ≠ 0 := by
    rw [hG.det_eq_prod_eigenvalues]
    simpa using hp
  intro hn
  rw [Matrix.det_mul, hn, zero_mul] at hd
  exact hd rfl

end Nonsingular

theorem regular_count (ha : Binary A) (hd : Regular A r) :
    (ones A : ℝ) = (Fintype.card ι : ℝ) * r := by
  rw [← ha.sum_entries]
  change ∑ i, degree A i = _
  simp only [hd.1, sum_const, card_univ, nsmul_eq_mul]

theorem regular_row (ha : Binary A) (hd : Regular A r) (i : ι) : rowSq A i = r := by
  calc
    _ = degree A i := by
      refine sum_congr rfl fun j _ => ?_
      rcases ha i j with hij | hij <;> simp [hij]
    _ = r := hd.1 i

theorem regular_energy (ha : Binary A) (hd : Regular A r) :
    energy A = (Fintype.card ι : ℝ) * r := by
  simp only [energy, regular_row ha hd, sum_const, card_univ, nsmul_eq_mul]

theorem regular_fourth_lower (ha : Binary A) (hd : Regular A r) :
    (Fintype.card ι : ℝ) * (2*r^2-r) ≤ fourth A := by
  have hq : ∑ i, ∑ j, A i j ^ 4 = (Fintype.card ι : ℝ) * r := by
    rw [← regular_count ha hd, ← ha.sum_entries]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases ha i j with hij | hij <;> simp [hij]
  have he := fourth_lower ha.nonneg
  simp only [regular_row ha hd, regular_row ha.transpose hd.transpose, hq,
    sum_const, card_univ, nsmul_eq_mul] at he
  linarith only [he]

theorem regular_norm (ha : Binary A) (hr : 3 ≤ r) (hd : Regular A r) (z : ι → ℝ) :
    (∑ j, (∑ i, A i j * z i)^2) ≤ R r * ∑ i, (z i)^2 := by
  apply norm_bound (a := fun _ => 1) (b := fun _ => 1) ha hr
  · exact fun _ => zero_lt_one
  · exact fun _ => zero_lt_one
  · exact fun i => by rw [hd.1, mul_one]
  · exact fun j => by rw [hd.2, mul_one]
  · intro i j
    rcases ha i j with hij | hij <;> simp [hij]

theorem regular_formula (ha : Binary A) (hr : 3 ≤ r) (hd : Regular A r) :
    (Fintype.card ι : ℝ) * h₀ r + h₁ r * energy A -
      gamma r * ((Fintype.card ι : ℝ) * (2*r^2-r)) =
    2 * bound r (Fintype.card ι) (ones A) := by
  have he (n : ℝ) : n*h₀ r + h₁ r*(n*r) - gamma r*(n*(2*r^2-r)) =
      n*(h₀ r + 2*gamma r*R r + B r + C r) := by
    rw [B_identity hr]
    unfold C R
    ring
  rw [regular_energy ha hd, regular_count ha hd, he, projective_identity hr]
  unfold bound
  rw [mul_comm r (Fintype.card ι : ℝ), sub_self, mul_zero, add_zero]
  have hv := v_pos hr
  field_simp

end
end Precision.Plane
