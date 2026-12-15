module

public import SFM.Subquadratic

/-!
# One plan for each fair bit string

The plan is chosen before the table. Different strings can designate the
same plan. The counting statement below uses the strings themselves to
keep all multiplicities, even in a family with repeated plans.
-/

@[expose] public section
namespace SFM
open Finset Kernels ValueTree ValueTree.Affine
open scoped Classical

private theorem count_positions {Y : Type} (L : List Y) {b : ℕ}
    (e : (Fin b → Bool) ≃ Fin L.length) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun s => P (L.get (e s))).card =
      (L.map fun y => if P y then (1:ℕ) else 0).sum := by
  let v := fun y => if P y then (1:ℕ) else 0
  rw [card_filter]
  refine (Fintype.sum_equiv e _ (v ∘ L.get) (fun _ => rfl)).trans ?_
  rw [← Fin.sum_ofFn,← List.map_ofFn,List.ofFn_get]

/-- Every string uses at most the given number of calls, even on failure.
For each real submodular function at least two thirds of the strings
return a set whose value is at most that of every subset. -/
theorem subquadratic_fair_bits :
    ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      let d := ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1/1000000)⌉₊
      ∃ (b : ℕ) (F : Finset (Form (Finset α)))
          (p : (Fin b → Bool) → Plan F (Finset α) d),
        (∀ s f, (run f (tree F (p s))).1 ≤ d) ∧
        ∀ f : Finset α → ℝ, (∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) →
          2 * 2^b ≤ 3 * (univ.filter fun s =>
            ∀ A, f (run f (tree F (p s))).2 ≤ f A).card := by
  obtain ⟨N,H⟩ := subquadratic_affine
  refine ⟨N,?_⟩
  intro α _ _ hn
  obtain ⟨F,b,L,hl,hd,hf⟩ := H α hn
  let e : (Fin b → Bool) ≃ Fin L.length :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,hl])
  refine ⟨b,F,fun s => L.get (e s),fun s => hd _ (L.get_mem (e s)),?_⟩
  intro f hs
  have ht := (Search.fraction F L b hl f).mp (hf f hs)
  rw [hl,Search.count_eq, hits,List.map_map] at ht
  rw [count_positions L e (fun p => ∀ A, f (run f (tree F p)).2 ≤ f A)]
  refine ht.trans_eq (congrArg (fun z : ℕ => 3*z) (congrArg List.sum ?_))
  apply List.map_congr_left
  intro p _
  by_cases hp : IsMinimizer f (run f (tree F p)).2
  · have ep : ∀ A, f (run f (tree F p)).2 ≤ f A := hp
    simp only [Function.comp_apply,ite_eq_left hp,ite_eq_left ep]
  · have ep : ¬∀ A, f (run f (tree F p)).2 ≤ f A := hp
    simp only [Function.comp_apply,ite_eq_right hp,ite_eq_right ep]

end SFM
