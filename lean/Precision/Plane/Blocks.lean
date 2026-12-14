module

public import Precision.Plane.Basic

/-!
# Row classes from the Gram identity

Subtract the diagonal shift from the row Gram matrix. A nonzero entry
of the resulting matrix is at least one, since it is either a diagonal
entry or a sum with a common incidence. The Gram identity then makes the
squared distance between the corresponding rows nonpositive. Their
supports coincide, giving the class labels and the block sizes.
-/

@[expose] public section
namespace Precision.Plane
open Finset Precision.Det
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {r : ℝ}

private def part (A : Matrix ι ι ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  A * Aᵀ - t r • (1 : Matrix ι ι ℝ)

private theorem part_entry (A : Matrix ι ι ℝ) (r : ℝ) (i k : ι) :
    part A r i k = (A * Aᵀ) i k - (if i = k then t r else 0) := by
  simp [part, Matrix.one_apply, mul_ite]

private theorem part_diag (ha : Binary A) (hd : Regular A r) (i : ι) :
    part A r i i = 1 := by
  have hdg : (A * Aᵀ) i i = r := by
    rw [Matrix.mul_apply, ← hd.1 i]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply]
    rcases ha i j with h | h <;> simp [h]
  rw [part_entry, ite_eq_left rfl, hdg, t]
  ring

private theorem part_symm (A : Matrix ι ι ℝ) (r : ℝ) (i k : ι) :
    part A r i k = part A r k i := by
  by_cases h : i = k
  · rw [h]
  rw [part_entry, part_entry, ite_eq_right h, ite_eq_right (Ne.symm h),
    sub_zero, sub_zero, Matrix.mul_apply, Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem part_sum (hd : Regular A r) (i : ι) :
    ∑ j, part A r i j = v r := by
  have hc (j : ι) : ∑ k, A i j * A k j = A i j * r := by
    rw [← mul_sum, show ∑ k, A k j = r from hd.2 j]
  simp only [part_entry, Matrix.mul_apply, Matrix.transpose_apply, sum_sub_distrib]
  rw [sum_comm, sum_congr rfl (fun j _ => hc j), ← sum_mul,
    show ∑ j, A i j = r from hd.1 i]
  simp [v, R, sq]

private theorem part_one_le (ha : Binary A) (hd : Regular A r) {i k : ι}
    (h : part A r i k ≠ 0) : 1 ≤ part A r i k := by
  by_cases he : i = k
  · rw [he, part_diag ha hd]
  rw [part_entry, ite_eq_right he, sub_zero, Matrix.mul_apply] at h ⊢
  simp only [Matrix.transpose_apply] at h ⊢
  obtain ⟨j, hj, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  have hi := (ha i j).resolve_left fun e => hn (by rw [e, zero_mul])
  have hk := (ha k j).resolve_left fun e => hn (by rw [e, mul_zero])
  have hs := single_le_sum (f := fun l => A i l * A k l)
    (fun l _ => mul_nonneg (ha.nonneg i l) (ha.nonneg k l)) hj
  rwa [hi, hk, one_mul] at hs

private theorem part_dot (hg : Gram A r) (i k : ι) :
    ∑ j, part A r i j * part A r k j = v r * part A r i k := by
  have h : part A r * part A r = v r • part A r := by
    rw [← sq]
    exact hg
  calc
    _ = (part A r * part A r) i k := by
      rw [Matrix.mul_apply]
      exact sum_congr rfl fun j _ => by rw [part_symm A r k j]
    _ = _ := by rw [h, Matrix.smul_apply, smul_eq_mul]

private theorem part_rows_eq (ha : Binary A) (hr : 3 ≤ r) (hd : Regular A r)
    (hg : Gram A r) {i k : ι} (h : part A r i k ≠ 0) (j : ι) :
    part A r i j = part A r k j := by
  have hm := mul_le_mul_of_nonneg_left (part_one_le ha hd h) (v_pos hr).le
  have hz : ∑ l, (part A r i l - part A r k l)^2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    calc
      _ = ∑ l, (part A r i l * part A r i l + part A r k l * part A r k l -
          2 * (part A r i l * part A r k l)) := by
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ 0 := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, part_dot hg, part_dot hg,
          part_dot hg, part_diag ha hd, part_diag ha hd]
        linarith only [hm]
  exact sub_eq_zero.mp ((sum_sq_eq_zero_iff univ
    (fun l => part A r i l - part A r k l)).mp hz j (mem_univ j))

/-- The row classes have order v and the Gram matrix consists of one
all-ones block on each class, together with the diagonal shift t. -/
theorem row_classes (ha : Binary A) (hr : 3 ≤ r) (hd : Regular A r) (hg : Gram A r) :
    RowClasses A r := by
  let c (i : ι) := univ.filter fun k => part A r i k = 1
  have hc (i k : ι) : part A r i k = if c i = c k then 1 else 0 := by
    by_cases h : c i = c k
    · rw [ite_eq_left h]
      have hk : k ∈ c k := mem_filter.mpr ⟨mem_univ _, part_diag ha hd k⟩
      rw [← h] at hk
      exact (mem_filter.mp hk).2
    rw [ite_eq_right h]
    by_contra hn
    apply h
    exact filter_congr fun j _ => by rw [part_rows_eq ha hr hd hg hn j]
  refine ⟨c, ?_, ?_⟩
  · intro i
    rw [← part_sum hd i]
    have hh (k : ι) : part A r i k = if c k = c i then 1 else 0 :=
      (part_symm A r i k).trans (hc k i)
    simp only [hh, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  · intro i k
    have he := hc i k
    rw [part_entry] at he
    exact sub_eq_iff_eq_add'.mp he

end
end Precision.Plane
