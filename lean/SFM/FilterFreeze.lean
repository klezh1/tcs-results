module
public import SFM.Layers

/-!
# A comparison metric determined by the field coordinates alone

Capping a scaled maximum difference at two preserves the triangle
inequality. Every bounded metric separated by the given fields lies
below this one. Its values are unchanged when the ambient payment
metric changes away from a fixed list of labels.
-/

@[expose] public section
namespace SFM.BaseField
open Finset
noncomputable section

variable {γ Z : Type} [Fintype Z] [Nonempty Z] (z : Z → γ → ℝ) (C : ℝ)

def frozen (i j : γ) := min 2 (C * univ.sup' univ_nonempty (fun w => |z w i - z w j|))

theorem frozen_bound (i j : γ) : frozen z C i j ≤ 2 := min_le_left _ _

theorem frozen_separates (i j : γ) :
    ∃ w, frozen z C i j ≤ C * |z w i - z w j| := by
  obtain ⟨w,_,hw⟩ := exists_mem_eq_sup' univ_nonempty (fun w => |z w i - z w j|)
  exact ⟨w,(min_le_right _ _).trans_eq (congrArg (C * ·) hw)⟩

variable {C}

theorem frozen_dominates (hC : 0 ≤ C) (i j : γ) {a : ℝ} (ha : a ≤ 2)
    (hs : ∃ w, a ≤ C * |z w i - z w j|) : a ≤ frozen z C i j := by
  obtain ⟨w,hw⟩ := hs
  exact le_min ha (hw.trans (mul_le_mul_of_nonneg_left
    (le_sup' (fun u => |z u i - z u j|) (mem_univ w)) hC))

theorem frozen_metric (hC : 0 ≤ C) : Layers.IsPseudometric (frozen z C) := by
  let g := fun i j => univ.sup' univ_nonempty (fun w => |z w i - z w j|)
  have hg (i j : γ) : 0 ≤ frozen z C i j :=
    frozen_dominates z hC i j zero_le_two
      ⟨Classical.arbitrary Z,mul_nonneg hC (abs_nonneg _)⟩
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨w,hw⟩ := frozen_separates z C i i
    exact le_antisymm (by simpa only [sub_self,abs_zero,mul_zero] using hw) (hg i i)
  · intro i j
    obtain ⟨w,hw⟩ := frozen_separates z C i j
    obtain ⟨u,hu⟩ := frozen_separates z C j i
    exact le_antisymm (frozen_dominates z hC j i (frozen_bound z C i j)
      ⟨w,hw.trans_eq (by rw [abs_sub_comm])⟩)
      (frozen_dominates z hC i j (frozen_bound z C j i) ⟨u,hu.trans_eq (by rw [abs_sub_comm])⟩)
  · intro i j k
    by_cases hij : 2 ≤ C * g i j
    · rw [show frozen z C i j = 2 from min_eq_left hij]
      exact (frozen_bound z C i k).trans (le_add_of_nonneg_right (hg j k))
    by_cases hjk : 2 ≤ C * g j k
    · rw [show frozen z C j k = 2 from min_eq_left hjk]
      exact (frozen_bound z C i k).trans (le_add_of_nonneg_left (hg i j))
    rw [show frozen z C i j = C * g i j from min_eq_right (le_of_not_ge hij),
      show frozen z C j k = C * g j k from min_eq_right (le_of_not_ge hjk),← mul_add]
    obtain ⟨w,hw⟩ := frozen_separates z C i k
    exact hw.trans (mul_le_mul_of_nonneg_left ((abs_sub_le (z w i) (z w j) (z w k)).trans
      (add_le_add (le_sup' (fun u => |z u i - z u j|) (mem_univ w))
        (le_sup' (fun u => |z u j - z u k|) (mem_univ w)))) hC)

end
end SFM.BaseField
