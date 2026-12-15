module
public import SFM.SparseBoard

/-!
# Exact accounting for the joint board

The geometric profile uses the original fields. The pilot itself uses
their translations, the plain prefix codes, and possibly a blank
stored list. This identity compares the charges inside any enlargement.
-/

@[expose] public section
namespace SFM.Sparse.Board
open Finset BaseField BaseField.Slots Widths Folds Parity
noncomputable section

variable {α Y Z β : Type} [Fintype α] [Fintype Y] [Fintype Z] [Fintype β] [DecidableEq β]
  {m N : ℕ} {a δ u R : ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {s : Budget.Scale}

omit [Fintype α] [Fintype Y] [Fintype Z] [Fintype β] [DecidableEq β] in
theorem pull (e : β → α) (y : Y → α → ℝ) (z : Z → α → ℝ) :
    (fun k => Sum.elim y z k ∘ e) = Sum.elim (fun k => y k ∘ e) (fun k => z k ∘ e) := by
  funext k
  cases k <;> rfl

omit [Fintype α] in
theorem blanks (N : ℕ) (b u : ℝ) {f : Finset β → ℝ} {g q : β → ℝ}
    (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i)
    (Z : Type) [Fintype Z] :
    CountSort.energy (masks N b u q (0 : Z → β → ℝ)) f g = 0 := by
  apply sum_eq_zero
  rintro ⟨⟨k,t⟩,j⟩ _
  cases t <;> simp only [masks,score,Bool.false_eq_true,ite_false,ite_true,Pi.zero_apply,
    add_zero,sub_zero] <;> exact upper_tight hf he hg hq _

variable (B : Board m N a δ u q y z)
include B

theorem energy (s : Budget.Scale) (R : ℝ) (j k : Fin m) (e : β → α)
    {f : Finset β → ℝ} {g : β → ℝ} (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f (q ∘ e) = ∑ i, (q ∘ e) i * g i) :
    let b := midpoint a δ u
    CountSort.energy (masks N b u (q ∘ e) (fun w => fields s R N a δ u j k q y z w ∘ e)) f g =
      CountSort.energy (masks N b u (q ∘ e)
        (adjusted a δ u j (fun w => y w ∘ e))) f g +
      if R ≤ s.n ^ ((-1:ℝ)/3) then CountSort.energy (masks N b u (q ∘ e)
        (adjusted a δ u k (fun w => z w ∘ e))) f g else 0 := by
  dsimp only [fields]
  rw [pull,pull,sum_energy,sum_energy,names_zero B.guard e B.fresh.positive δ q hf he hg hq,
    add_zero,old]
  split
  · rfl
  · exact congrArg (_ + ·) (blanks _ _ _ hf he hg hq Z)

end
end SFM.Sparse.Board
