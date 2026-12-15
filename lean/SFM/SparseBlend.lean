module
public import SFM.SparseReflect
public import SFM.SparseSignature

/-!
# One pilot for two phase choices

Stored and fresh slots form the ordinary signed grid of the list of
adjusted fields. An equal signature implies every componentwise
comparison used for the sparse pressure bound. The mask energy is
exactly additive over the two batches.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots
noncomputable section

variable {α Y Z : Type} {m N : ℕ} {a δ u : ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ}

def blend (a δ u : ℝ) (j k : Fin m) (y : Y → α → ℝ) (z : Z → α → ℝ) :
    Y ⊕ Z → α → ℝ :=
  Sum.elim (adjusted a δ u j y) (adjusted a δ u k z)

theorem blend_tracks (By : Batch m N a δ u q y) (Bz : Batch m N a δ u q z)
    (hy : Margin N a u q y) (hz : Margin N a u q z) (j k : Fin m) :
    Tracks N a (midpoint a δ u) u q (blend a δ u j k y z) := by
  refine ⟨By.positive,By.mid_range.1,By.mid_range.2,?_⟩
  rintro x ⟨v|v,s⟩
  · exact (By.adjusted_tracks hy j).scores x (v,s)
  · exact (Bz.adjusted_tracks hz k).scores x (v,s)

theorem Match.translated [Fintype α] (B : Batch m N a δ u q z)
    (hz : Margin N a u q z) (j : Fin m) {x w : α}
    (e : signature N (midpoint a δ u) u q (adjusted a δ u j z) x =
      signature N (midpoint a δ u) u q (adjusted a δ u j z) w) :
    Match u q z x w := by
  let t := B.adjusted_tracks hz j
  let A := (univ : Finset α)
  refine ⟨A,mem_univ _,mem_univ _,N,a,midpoint a δ u,
    fun i x => adjusted a δ u j z i x.val,fun i x w => difference _ _ _ _ _ _ _ _,
    ⟨B.positive,t.low,t.high,?_⟩,?_⟩
  · rintro x ⟨v,s⟩
    cases s
    · exact t.scores x.val (v,false)
    · exact t.scores x.val (v,true)
  · funext ⟨v,s⟩
    cases s
    · exact congrFun e (v,false)
    · exact congrFun e (v,true)

theorem blend_match [Fintype α] (By : Batch m N a δ u q y) (Bz : Batch m N a δ u q z)
    (hy : Margin N a u q y) (hz : Margin N a u q z) (j k : Fin m)
    {x w : α} (e : signature N (midpoint a δ u) u q (blend a δ u j k y z) x =
      signature N (midpoint a δ u) u q (blend a δ u j k y z) w) :
    Match u q y x w ∧ Match u q z x w := by
  refine ⟨Match.translated By hy j ?_,Match.translated Bz hz k ?_⟩
  · funext ⟨v,s⟩
    exact congrFun e (.inl v,s)
  · funext ⟨v,s⟩
    exact congrFun e (.inr v,s)

theorem blend_energy [Fintype α] [Fintype Y] [Fintype Z]
    (N : ℕ) (a δ u : ℝ) (j k : Fin m) (q : α → ℝ)
    (y : Y → α → ℝ) (z : Z → α → ℝ) (f : Finset α → ℝ) (g : α → ℝ) :
    CountSort.energy (masks N (midpoint a δ u) u q (blend a δ u j k y z)) f g =
      CountSort.energy (masks N (midpoint a δ u) u q (adjusted a δ u j y)) f g +
      CountSort.energy (masks N (midpoint a δ u) u q (adjusted a δ u k z)) f g := by
  simp only [CountSort.energy,Fintype.sum_prod_type,Fintype.sum_sum_type]
  rfl

end
end SFM.Sparse
