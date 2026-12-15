module

public import SFM.PriorComplete
public import SFM.RelativeGainUniformSearch
public import SFM.FrozenBankCeiling

/-!
# Subquadratic exact submodular minimization

Each distribution is fixed before the real table is chosen. A uniform
index in a list of length `2^b` uses exactly `b` fair bits. The call
bound is pathwise and counts repeated requests. Only the success
probability is averaged. The finite affine version also records the
branching alphabet, so a terminating search can produce the plans.
-/

@[expose] public section
namespace SFM
open Finset

/-- Finite branching by signs of rational affine forms of paid answers. -/
theorem subquadratic_affine :
    ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      ValueTree.Affine.Solves α ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1 / 1000000)⌉₊ :=
  Prior.Control.eventually_affine Prior.Control.sufficient

/-- The value-query statement of Theorem 19.2, with the leading constant one. -/
theorem subquadratic_sfm :
    ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      ValueTree.Solves α ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1 / 1000000)⌉₊ := by
  obtain ⟨N,H⟩ := subquadratic_affine
  exact ⟨N,fun α _ _ hn => (H α hn).value⟩

/-- The same theorem with the oracle, objective and probability made explicit. -/
theorem subquadratic_explicit :
    ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      let d := ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1 / 1000000)⌉₊
      ∃ (b : ℕ) (L : List (ValueTree (Finset α) (Finset α) d)),
        L.length = 2^b ∧
        (∀ t ∈ L, ∀ f, (ValueTree.run f t).1 ≤ d) ∧
        ∀ f : Finset α → ℝ, (∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) →
          (2 : ℝ) / 3 ≤ ((L.filter fun t =>
            decide (∀ A, f (ValueTree.run f t).2 ≤ f A)).length : ℝ) / L.length := by
  obtain ⟨N,H⟩ := subquadratic_sfm
  refine ⟨N,?_⟩
  intro α _ _ hα
  obtain ⟨b,L,hl,hd,hf⟩ := H α hα
  refine ⟨b,L,hl,hd,?_⟩
  intro f hs
  have he : ValueTree.hits L f =
      (L.filter fun t => decide (∀ A, f (ValueTree.run f t).2 ≤ f A)).length := by
    clear hl hd hf
    induction L with
    | nil => rfl
    | cons t L ih =>
      simp only [ValueTree.hits,List.map_cons,List.sum_cons,List.filter_cons] at ih ⊢
      split
      · next h =>
        have eq : ∀ A, f (ValueTree.run f t).2 ≤ f A := h
        rw [decide_eq_true eq,ite_eq_left (rfl : true = true),List.length_cons,ih,Nat.add_comm]
      · next h =>
        have eq : ¬ ∀ A, f (ValueTree.run f t).2 ≤ f A := h
        rw [decide_eq_false eq,ite_eq_right Bool.false_ne_true,zero_add,ih]
  rw [← he]
  exact hf f hs

/-- A certified search using the integer evaluation of the exact ceiling.
See `ValueTree.Affine.Search.exact_certified` for its specification. -/
theorem subquadratic_exact_search :
    ∃ N : ℕ, ValueTree.Affine.Search.ExactAbove N :=
  ValueTree.Affine.Search.exact_of_eventual subquadratic_affine

/-- An all-sizes bound with a universal constant, including the empty ground set. -/
theorem subquadratic_all_sizes :
    ∃ C : ℕ, 0 < C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α],
      ValueTree.Affine.Solves α ⌊(C:ℝ) * (Fintype.card α:ℝ)^((2:ℝ) - 1/1000000)⌋₊ :=
  ValueTree.Affine.uniform_bound subquadratic_affine

/-- For one fixed constant the integer query cap and exhaustive rational
search work at all dimensions. See `ValueTree.Affine.Search.certified`. -/
theorem subquadratic_uniform :
    ∃ C : ℕ, 0 < C ∧ ValueTree.Affine.Search.Uniform C :=
  ValueTree.Affine.Search.uniform_of_eventual subquadratic_affine

end SFM
