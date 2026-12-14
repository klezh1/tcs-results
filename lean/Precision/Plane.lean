module

public import Precision.Plane.Pairing

/-!
# Equality in the affine determinant bound

For r ≥ 3 equality among nonsingular binary matrices is equivalent
to a disjoint union of incidence matrices of planes of order r−1.
The cardinality, incidence and intersection conditions appear explicitly
in `PlaneBlocks`. Rows and columns can be permuted independently.
Conversely every such union is nonsingular and attains the bound.
-/

@[expose] public section
namespace Precision.Plane
open Finset Precision.Det
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {r : ℝ}

/-- A row of the Gram matrix has one diagonal entry r and v−1
off-diagonal entries one. All its other entries vanish. -/
theorem classes_fourth (hx : RowClasses A r) :
    fourth A = (Fintype.card ι : ℝ) * (2*r^2-r) := by
  obtain ⟨c,hsize,hc⟩ := hx
  have he (i k : ι) : (∑ j, A i j * A k j)^2 =
      (if c k = c i then (1 : ℝ) else 0) + (if i = k then r^2-1 else 0) := by
    change ((A * Aᵀ) i k)^2 = _
    rw [hc]
    by_cases h : i = k
    · subst k
      simp [t]
    rw [ite_eq_right h, ite_eq_right h, zero_add, add_zero]
    by_cases e : c i = c k
    · rw [ite_eq_left e, ite_eq_left e.symm, one_pow]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
      norm_num
  calc
    _ = ∑ _i : ι, (2*r^2-r) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [he, sum_add_distrib]
      rw [sum_ite_eq, ite_eq_left (mem_univ i), ← sum_filter,
        sum_const, nsmul_eq_mul, mul_one, hsize]
      unfold v R t
      ring
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- On a regular system the spectral identity is both necessary
and sufficient. For sufficiency it also fixes the fourth moment. -/
theorem regular_eq_iff_gram (ha : Binary A) (hne : A.det ≠ 0) (hr : 3 ≤ r)
    (hd : Regular A r) :
    Real.log |A.det| = bound r (Fintype.card ι) (ones A) ↔ Gram A r := by
  have hb := regular_norm ha hr hd
  have hs := spectral_eq_iff A r hr hne hb
  have hcost := regular_formula ha hr hd
  constructor
  · intro he
    apply hs.mp
    refine le_antisymm (spectral_bound A r hr hne hb) ?_
    have hf := mul_le_mul_of_nonneg_left (regular_fourth_lower ha hd) (gamma_pos hr).le
    rw [he]
    linarith only [hf, hcost]
  · intro hg
    have h := hs.mpr hg
    rw [classes_fourth (row_classes ha hr hd hg)] at h
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (h.trans hcost)

theorem blocks_of_eq (ha : Binary A) (hne : A.det ≠ 0) (hr : 3 ≤ r)
    (he : Real.log |A.det| = bound r (Fintype.card ι) (ones A)) : PlaneBlocks A r := by
  have hd := regular_of_eq ha hne hr he
  have hg := (regular_eq_iff_gram ha hne hr hd).mp he
  have ht : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have he' : Real.log |Aᵀ.det| = bound r (Fintype.card ι) (ones Aᵀ) := by
    rw [Matrix.det_transpose, regular_count ha.transpose hd.transpose,
      ← regular_count ha hd]
    exact he
  have hg' := (regular_eq_iff_gram ha.transpose ht hr hd.transpose).mp he'
  exact blocks_of_classes ha hr hd (row_classes ha hr hd hg)
    (row_classes ha.transpose hr hd.transpose hg')

/-- No nonsingularity hypothesis is needed for the converse. -/
theorem blocks_attain (ha : Binary A) (hr : 3 ≤ r) (hb : PlaneBlocks A r) :
    A.det ≠ 0 ∧ Real.log |A.det| = bound r (Fintype.card ι) (ones A) := by
  have hg := gram_of_classes (classes_of_blocks ha hb)
  have hn := det_ne_of_gram hr hg
  exact ⟨hn, (regular_eq_iff_gram ha hn hr hb.1).mpr hg⟩

/-- All equality cases of `Precision.Det.log_det_real`. -/
theorem equality_iff (ha : Binary A) (hne : A.det ≠ 0) (r : ℝ) (hr : 3 ≤ r) :
    Real.log |A.det| = bound r (Fintype.card ι) (ones A) ↔ PlaneBlocks A r :=
  ⟨blocks_of_eq ha hne hr, fun hb => (blocks_attain ha hr hb).2⟩

end
end Precision.Plane
