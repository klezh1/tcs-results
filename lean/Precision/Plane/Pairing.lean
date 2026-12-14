module

public import Precision.Plane.Blocks
public import Precision.Plane.Regular

/-!
# Matching the two partitions

The Gram identities partition the rows and columns separately. Give
each column the label of any incident row. That label is independent
of the choice, and two columns acquire the same label exactly when
they belong to the same column class.
-/

@[expose] public section
namespace Precision.Plane
open Finset Precision.Det
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {r : ℝ}

private def Coordinates (A : Matrix ι ι ℝ) (r : ℝ) (c : ι → Finset ι) : Prop :=
  ∀ i k, (A * Aᵀ) i k = (if i = k then t r else 0) + (if c i = c k then 1 else 0)

private theorem shares_iff (ha : Binary A) (hr : 3 ≤ r) {c : ι → Finset ι}
    (hc : Coordinates A r c) (i k : ι) :
    c i = c k ↔ ∃ j, A i j = 1 ∧ A k j = 1 := by
  have he := hc i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at he
  constructor
  · intro h
    have hp : ∑ j, A i j * A k j ≠ 0 := by
      rw [he, ite_eq_left h]
      split_ifs <;> have := t_pos hr <;> positivity
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hp
    exact ⟨j, (ha i j).resolve_left (fun h => hj (by rw [h, zero_mul])),
      (ha k j).resolve_left (fun h => hj (by rw [h, mul_zero]))⟩
  · rintro ⟨j,hij,hkj⟩
    by_contra h
    have hne : i ≠ k := fun e => h (congrArg c e)
    rw [ite_eq_right h, ite_eq_right hne, add_zero] at he
    have hp := single_le_sum (s := univ) (f := fun j => A i j * A k j)
      (fun l _ => mul_nonneg (ha.nonneg i l) (ha.nonneg k l)) (mem_univ j)
    rw [he, hij, hkj, one_mul] at hp
    exact (not_le_of_gt zero_lt_one) hp

private theorem meet_once {c : ι → Finset ι} (hc : Coordinates A r c)
    (i k : ι) (hne : i ≠ k) (he : c i = c k) : ∑ j, A i j * A k j = 1 := by
  have hh := hc i k
  rwa [Matrix.mul_apply, ite_eq_right hne, ite_eq_left he, zero_add] at hh

theorem blocks_of_classes (ha : Binary A) (hr : 3 ≤ r) (hd : Regular A r)
    (hx : RowClasses A r) (hy : RowClasses Aᵀ r) : PlaneBlocks A r := by
  obtain ⟨c, hsize, hc⟩ := hx
  obtain ⟨d, hsize', hd'⟩ := hy
  have rc := shares_iff ha hr (c := c) hc
  have cc := shares_iff ha.transpose hr (c := d) hd'
  have incident (j : ι) : ∃ i, A i j = 1 := by
    obtain ⟨i, h, _⟩ := (cc j j).mp rfl
    exact ⟨i, h⟩
  choose f hf using incident
  have same (i j : ι) (h : A i j = 1) : c i = c (f j) :=
    (rc i (f j)).mpr ⟨j,h,hf j⟩
  have eq (j l : ι) : c (f j) = c (f l) ↔ d j = d l := by
    constructor
    · intro he
      obtain ⟨q, hjq, hlq⟩ := (rc (f j) (f l)).mp he
      have h₁ := (cc j q).mpr ⟨f j, hf j, hjq⟩
      have h₂ := (cc l q).mpr ⟨f l, hf l, hlq⟩
      exact h₁.trans h₂.symm
    · intro he
      obtain ⟨i, hij, hil⟩ := (cc j l).mp he
      exact (same i j hij).symm.trans (same i l hil)
  refine ⟨hd, c, fun j => c (f j), hsize, ?_, same, meet_once hc, ?_⟩
  · intro j
    simpa only [eq] using hsize' j
  · intro j l hne he
    exact meet_once (A := Aᵀ) hd' j l hne ((eq j l).mp he)

/-- Distinct row labels forbid a common column. -/
theorem classes_of_blocks (ha : Binary A) (hb : PlaneBlocks A r) : RowClasses A r := by
  obtain ⟨hd,c,d,hc,_,hedge,hrow,_⟩ := hb
  refine ⟨c,hc,fun i k => ?_⟩
  by_cases h : i = k
  · subst k
    have he : (A * Aᵀ) i i = rowSq A i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, rowSq, sq]
    rw [he, regular_row ha hd, ite_eq_left rfl, ite_eq_left rfl, t]
    ring
  rw [ite_eq_right h, zero_add, Matrix.mul_apply]
  by_cases he : c i = c k
  · rw [ite_eq_left he]
    exact hrow i k h he
  · rw [ite_eq_right he]
    refine sum_eq_zero fun j _ => ?_
    rw [Matrix.transpose_apply]
    rcases ha i j with hij | hij
    · rw [hij, zero_mul]
    rcases ha k j with hkj | hkj
    · rw [hkj, mul_zero]
    exact (he ((hedge i j hij).trans (hedge k j hkj).symm)).elim

/-- The indicator matrix of equal labels squares to itself times
the common class size. -/
theorem gram_of_classes (hx : RowClasses A r) : Gram A r := by
  obtain ⟨c,hsize,hc⟩ := hx
  let W := A * Aᵀ - t r • (1 : Matrix ι ι ℝ)
  have hw (i k : ι) : W i k = if c i = c k then 1 else 0 := by
    simp [W, hc, Matrix.one_apply, mul_ite]
  change W^2 = v r • W
  rw [sq]
  ext i k
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hw]
  by_cases he : c i = c k
  · rw [ite_eq_left he, mul_one, ← hsize k]
    calc
      _ = ∑ j, if c j = c k then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [hw, hw, he]
        by_cases h : c j = c k <;> simp [h]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right he, mul_zero]
    refine sum_eq_zero fun j _ => ?_
    rw [hw, hw]
    by_cases h : c i = c j
    · rw [ite_eq_right (show c j ≠ c k from fun h' => he (h.trans h')), mul_zero]
    · rw [ite_eq_right h, zero_mul]

end
end Precision.Plane
