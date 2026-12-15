module
public import SFM.SparseBoard

/-!
# Separation by the public board in every window

Fine windows use the paid common fields. Coarse windows need only
plain prefix masks, since a code of magnitude one eighth of a slot
is then sufficient to absorb the boost.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots
noncomputable section

variable {α χ : Type} {q w : α → ℝ} {raw D : α → α → ℝ}
  {lift : α ↪ χ} {l : χ → χ → ℝ} {r : ℝ} {s : Budget.Scale}

theorem Live.boost_coarse (live : Live s lift q w raw l r)
    (hw : ∀ i, w i ≤ s.p (-15872000))
    (ht : ∀ i j, D i j ≤ max (basal s w q raw i j) (s.p (-14911999))) (i j : α) :
    D i j ≤ s.p (-14911999) + |q i - q j|/16 :=
  (ht i j).trans (max_le (live.coarse hw i j)
    (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (by norm_num))))

namespace Board
variable {Y Z : Type} [Fintype α] {m N : ℕ} {a δ u R c : ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ}

theorem separates (B : Board m N a δ u q y z)
    (pad : Function.Surjective (code α Y))
    (hd : ∀ i, D i i = 0) (hc : 1 ≤ c)
    (hz : ∀ i j, ∃ k, D i j ≤ c * |z k i - z k j|)
    (hcoarse : ∀ i j, D i j ≤ s.p (-14911999) + |q i - q j|/16)
    (hu : R ≤ s.p 1 * u) (x w : Fin m) (i j : α) :
    ∃ k, D i j ≤ c *
      |fields s R N a δ u x w q y z k i - fields s R N a δ u x w q y z k j| := by
  by_cases hR : R ≤ s.n ^ ((-1:ℝ)/3)
  · obtain ⟨k,hk⟩ := hz i j
    refine ⟨.inr (.inl k),?_⟩
    change D i j ≤ c * |old s R a δ u w z k i - old s R a δ u w z k j|
    rwa [old,ite_eq_left hR,difference]
  · have hh : ∀ i j, D i j ≤ u/32 + |q i - q j|/16 := by
      intro i j
      linarith only [coarse_size (le_of_not_ge hR) hu,hcoarse i j]
    obtain ⟨k,hk⟩ := Safe.separates B.fresh.positive N (midpoint a δ u) δ hd hh i j
    obtain ⟨t,rfl⟩ := pad k
    refine ⟨.inr (.inr t),?_⟩
    change D i j ≤ c * |names s R N a δ u q t i - names s R N a δ u q t j|
    simp only [names,safety,ite_eq_right hR]
    exact hk.trans (le_mul_of_one_le_left (abs_nonneg _) hc)

theorem restricted_slots (B : Board m N a δ u q y z)
    (j k : Fin m) {β : Type} (e : β → α) {x w : β}
    (hs : signature N (midpoint a δ u) u (q ∘ e)
      (fun t => fields s R N a δ u j k q y z t ∘ e) x =
      signature N (midpoint a δ u) u (q ∘ e)
      (fun t => fields s R N a δ u j k q y z t ∘ e) w) :
    Match u q y (e x) (e w) ∧ (R ≤ s.n ^ ((-1:ℝ)/3) → Match u q z (e x) (e w)) := by
  apply B.slots j k
  funext ⟨t,p⟩
  cases p
  · exact congrFun hs (t,false)
  · exact congrFun hs (t,true)

end Board
end
end SFM.Sparse
