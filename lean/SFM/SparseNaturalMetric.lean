module
public import SFM.Layers

/-!
# The largest comparison distance justified by local data

A row can have different valid payment metrics at different visits.
Take their common upper envelope over all possible metrics justified
by the two public field lists. This is still a pseudometric, and its
definition uses neither the ambient ground set nor the current reset.
-/

@[expose] public section
namespace SFM.Sparse.NaturalMetric
open Finset Layers
open scoped Classical
noncomputable section

variable {B Y Z : Type} {C : ℝ} {y : Y → B → ℝ} {z : Z → B → ℝ}
  {D : B → B → ℝ}

structure Valid (C : ℝ) (y : Y → B → ℝ) (z : Z → B → ℝ) (D : B → B → ℝ) : Prop where
  metric : IsPseudometric D
  bounded : ∀ i j, D i j ≤ 1
  main : ∀ i j, ∃ k, D i j ≤ C * |y k i - y k j|
  tie : ∀ i j, ∃ k, D i j ≤ C * |z k i - z k j|

def values (C : ℝ) (y : Y → B → ℝ) (z : Z → B → ℝ) (i j : B) :=
  {x : ℝ | ∃ D, Valid C y z D ∧ x = D i j}

def top (C : ℝ) (y : Y → B → ℝ) (z : Z → B → ℝ) (i j : B) :=
  sSup (values C y z i j)

namespace Valid
variable (h : Valid C y z D)
include h

theorem inhabited (i j : B) : (values C y z i j).Nonempty :=
  ⟨D i j,D,h,rfl⟩

theorem le (i j : B) : D i j ≤ top C y z i j := by
  apply le_csSup _ (show D i j ∈ values C y z i j from ⟨D,h,rfl⟩)
  exact ⟨1,fun _ ⟨_,he,e⟩ => e.le.trans (he.bounded i j)⟩

theorem upper (i j : B) {u : ℝ} (hu : ∀ E, Valid C y z E → E i j ≤ u) :
    top C y z i j ≤ u :=
  csSup_le (h.inhabited i j) fun _ ⟨_,he,e⟩ => e.le.trans (hu _ he)

theorem pseudo : IsPseudometric (top C y z) := by
  refine ⟨fun i => ?_,fun i j => ?_,fun i j k => ?_⟩
  · exact le_antisymm (h.upper _ _ fun _ he => (he.metric.self i).le)
      ((h.metric.self i).ge.trans (h.le i i))
  · exact le_antisymm (h.upper _ _ fun _ he => (he.metric.symm i j).le.trans (he.le _ _))
      (h.upper _ _ fun _ he => (he.metric.symm j i).le.trans (he.le _ _))
  · exact h.upper _ _ fun _ he =>
      (he.metric.triangle i j k).trans (add_le_add (he.le i j) (he.le j k))

theorem max_witness {W : Type} [Fintype W] (f : W → ℝ) (i j : B)
    (hw : ∀ E, Valid C y z E → ∃ t, E i j ≤ f t) :
    ∃ t, top C y z i j ≤ f t := by
  obtain ⟨t,_⟩ := hw D h
  obtain ⟨u,_,hu⟩ := exists_max_image univ f ⟨t,mem_univ _⟩
  refine ⟨u,h.upper i j ?_⟩
  intro E he
  obtain ⟨v,hv⟩ := hw E he
  exact hv.trans (hu v (mem_univ _))

theorem valid [Fintype Y] [Fintype Z] : Valid C y z (top C y z) :=
  ⟨h.pseudo,fun i j => h.upper i j fun _ he => he.bounded i j,
    fun i j => h.max_witness (fun k => C * |y k i - y k j|) i j fun _ he => he.main i j,
    fun i j => h.max_witness (fun k => C * |z k i - z k j|) i j fun _ he => he.tie i j⟩

end Valid
end
end SFM.Sparse.NaturalMetric

