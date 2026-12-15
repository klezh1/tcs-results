module
public import SFM.SparsePhaseSelection

/-!
# Success after expanding all fresh trials

The public winner does not depend on which stored shift happened to
be cheap. Failure means no qualifying stored shift can witness a
successful fresh draw. Its probability is bounded using any one
qualifying shift fixed before the fresh word.
-/

@[expose] public section
namespace SFM.Sparse.Phase
open Finset BaseField Kernels FiniteMenu FiniteMenu.Trial SlabSlack
open scoped Classical
noncomputable section

variable {X : Type*} {r K v d : ℕ}
  (D : PublicDraw (Fin r → X) K) (P : Profile X) (V : Fin v → X → ℝ) (B : ℝ)

def stored (e : Fin (r*v)) := (finProdFinEquiv.symm e).2

theorem at_index (i : Fin r) (j : Fin v) : stored (index i j) = j := by
  rw [stored,index,Equiv.symm_apply_apply]

def Hit (d : ℕ) (i : Fin K) :=
  ∃ e, Quality D P d (V e) B ∧ P.failed d (V e) B (D.codes.decode i) = 0

theorem failure (h : ∃ e, Quality D P d (V e) B) :
    ∑ i, D.codes.law.p i * (if ¬ Hit D P V B d i then (1:ℝ) else 0) ≤ (1/2:ℝ)^r := by
  obtain ⟨e,he⟩ := h
  refine le_trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (D.codes.law.nonneg i)) he.tail
  by_cases ha : ∃ j, P.good d (V e) B (D.codes.decode i j)
  · have hf : P.failed d (V e) B (D.codes.decode i) = 0 := by
      rw [Profile.failed,ite_eq_left ha]
    rw [ite_eq_right (not_not.mpr (show Hit D P V B d i from ⟨e,he,hf⟩)),hf]
  · rw [Profile.failed,ite_eq_right ha]
    split <;> norm_num

end
end SFM.Sparse.Phase

