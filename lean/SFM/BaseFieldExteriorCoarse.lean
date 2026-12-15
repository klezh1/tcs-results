module

public import SFM.BaseFieldExterior

/-!
# Untouched coarse positions need no comparisons

The safety code can change a shifted value but cannot change its
threshold tests. All ordinary fields on two unsupported positions
are equal. The resulting tally is monotone in the old position.
-/

@[expose] public section
namespace SFM.Sparse.Board
open Finset BaseField BaseField.Slots Widths Parity Repair
noncomputable section

variable {α Y Z ι : Type} [Fintype α] {s : Budget.Scale} {m N : ℕ}
    {q : α → ℝ} {y : Y → α → ℝ} {z : Z → α → ℝ} {R a δ u : ℝ}

private theorem names_mono (hu : 0 < u) (G : Guard N a u) (δ : ℝ)
    {x v : α} (hv : q v ≤ q x) (w : Option Y) (b : Bool) (t : Fin N)
    (he : v ∈ masks N (midpoint a δ u) u q (names s R N a δ u q) ((w,b),t)) :
    x ∈ masks N (midpoint a δ u) u q (names s R N a δ u q) ((w,b),t) := by
  let k : Safe.Index α := safety s R w
  change v ∈ masks N (midpoint a δ u) u q
    (Safe.fields N (midpoint a δ u) u δ q) ((k,b),t) at he
  change x ∈ masks N (midpoint a δ u) u q
    (Safe.fields N (midpoint a δ u) u δ q) ((k,b),t)
  cases b with
  | true =>
    rw [Safe.plus_mask hu,mem_upperSet] at he ⊢
    exact he.trans hv
  | false =>
    obtain ⟨M,rfl⟩ := G.origin
    rw [Safe.minus_mask hu M δ q k t] at he ⊢
    split <;> simp_all only [ite_true,ite_false,mem_univ,notMem_empty]

theorem coarse_mask (hr : ¬ R ≤ s.n ^ ((-1:ℝ)/3)) (hu : 0 < u) (G : Guard N a u)
    (δ : ℝ) (z : Z → α → ℝ) (j k : Fin m) {x v : α} (hv : q v ≤ q x)
    (hy : ∀ t, y t x = y t v) (w : (Fields α Y Z × Bool) × Fin N)
    (he : v ∈ masks N (midpoint a δ u) u q (fields s R N a δ u j k q y z) w) :
    x ∈ masks N (midpoint a δ u) u q (fields s R N a δ u j k q y z) w := by
  obtain ⟨⟨t | t | t,b⟩,v'⟩ := w
  · cases b <;> simp only [masks,score,mem_upperSet,Bool.false_eq_true,ite_false,ite_true,
      Pi.sub_apply,Pi.add_apply,fields,Sum.elim_inl,adjusted,hy] at he ⊢ <;>
      exact he.trans (by gcongr)
  · cases b <;> simp only [masks,score,mem_upperSet,Bool.false_eq_true,ite_false,ite_true,
      fields,Sum.elim_inr,Sum.elim_inl,old,hr,Pi.zero_apply,
      add_zero,sub_zero] at he ⊢ <;> exact he.trans hv
  · exact names_mono hu G δ hv t b v' (s := s) (R := R) he

variable [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z]

theorem coarse_key (hr : ¬ R ≤ s.n ^ ((-1:ℝ)/3)) (hu : 0 < u) (G : Guard N a u)
    (δ : ℝ) (z : Z → α → ℝ) (j k : Fin m) (r : ι → α)
    {F H : Finset ι} {x v : ι} (hv : q (r v) ≤ q (r x))
    (hy : ∀ t, y t (r x) = y t (r v)) (hc : category F H v ≤ category F H x) :
    let z' := fun t => fields s R N a δ u j k q y z t ∘ r
    key N (midpoint a δ u) u (q ∘ r) z' F H v ≤
      key N (midpoint a δ u) u (q ∘ r) z' F H x := by
  intro z'
  rw [← not_lt,key_lt,invertedPair,not_or]
  refine ⟨not_lt_of_ge hc,fun h => (not_le_of_gt h.2) ?_⟩
  apply card_le_card
  intro w hw
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hm (i : ι) : i ∈ masks N (midpoint a δ u) u (q ∘ r) z' w ↔
      r i ∈ masks N (midpoint a δ u) u q (fields s R N a δ u j k q y z) w := by
    simp only [masks,mem_upperSet,score]
    split <;> rfl
  exact (hm x).mpr (coarse_mask hr hu G δ z j k hv hy w ((hm v).mp (mem_filter.mp hw).2))

end
end SFM.Sparse.Board
