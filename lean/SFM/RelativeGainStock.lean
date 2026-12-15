module
public import SFM.FiniteMenuGlobal

/-!
# Projected affine menus for weighted windows

Projection through the minor's address map commutes with every rational
linear combination, including the offset correction. In particular,
every partial sum used by the window lottery belongs to the fixed
physical menu, regardless of the active minor or its paid history.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset Kernels Catalogue
open scoped Classical
noncomputable section

variable {P Q : Type} [Fintype P] (φ : P → Q) (o : Option Q)

theorem project_zero : project φ o (const 0) = const 0 := by
  apply form_ext <;> simp [project, push, Form.combine, const]

theorem project_combine (a b : Form P) (u v : ℚ) :
    project φ o (a.combine b u v) =
      (project φ o a).combine (project φ o b) u v := by
  have he : push φ (a.combine b u v) = (push φ a).combine (push φ b) u v := by
    apply form_ext
    · rfl
    intro q
    simp only [push, Form.combine, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : φ p = q <;> simp [h]
  rw [project, he, project, project]
  apply form_ext <;> simp only [Form.combine, sum_add_distrib, ← mul_sum] <;> intros <;> ring

section Family

variable {φ : P → Q} {o : Option Q} {F : Finset (Form P)} {G : Finset (Form Q)}
    (h : ∀ a ∈ F, project φ o a ∈ G)
include h

theorem project_step (C : Finset ℚ) :
    ∀ a ∈ step F C, project φ o a ∈ step G C := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact step_subset _ _ (h _ ha)
  obtain ⟨⟨a,b,u,v⟩, _, rfl⟩ := mem_image.mp ha
  rw [project_combine]
  exact mem_step (h _ a.property) (h _ b.property) u.property v.property

theorem project_expand (C : Finset ℚ) (d : ℕ) :
    ∀ a ∈ expand F C d, project φ o a ∈ expand G C d := by
  induction d with
  | zero => exact h
  | succ _ ih => exact project_step ih C

theorem project_totals (N : ℕ) :
    ∀ a ∈ totals F N, project φ o a ∈ totals G N := by
  apply project_expand
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · rw [project_zero]
    exact mem_insert_self ..
  · exact mem_insert_of_mem (h _ ha)

end Family

namespace Global

variable {n m : ℕ} (A : Global n)

/-- At any local dimension the free signs are bisection rectangles and
subtotals of their rationally weighted combinations. -/
def windows (m : ℕ) : Forms m :=
  totals (step (MeasuredSample.rectForms (Fin m)) A.numbers) A.bound

theorem window_subset (hm : m ≤ n) :
    projections (Addr n) (A.windows m) ⊆ A.sums := by
  intro a ha
  obtain ⟨⟨φ,o,b⟩,_,rfl⟩ := mem_image.mp ha
  have hr : ∀ r ∈ MeasuredSample.rectForms (Fin m), project φ o r ∈ A.measured := by
    intro r h
    exact A.fixed_minor ⟨m,Nat.lt_succ_of_le hm⟩
      (project_mem (mem_union_left _ (mem_union_left _ h)) φ o)
  exact project_totals (project_step hr A.numbers) A.bound b.val b.property

theorem window_project (hm : m ≤ n) (φ : Addr m → Addr n) (o : Option (Addr n)) :
    Projected (menu (A.windows m)) φ o A.target :=
  projected_of_forms ((A.window_subset hm).trans (A.sums_in.trans A.aggregate_in)) φ o

end Global
end
end SFM.FiniteMenu
