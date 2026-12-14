module

public import SFM.SignBase
public import SFM.Widths
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Greedy support and finite thresholds

An injective rank sorting the scores in decreasing order makes every upper
threshold a prefix. Its greedy vector realizes the finite Lovász sum, for any
tie rule. Sorting a lexicographic refinement yields an actual permutation, so
the sum is the maximum over all orders and also over all bases.
-/

@[expose] public section

namespace SFM.Greedy

open Finset SignBase Widths

variable {α β : Type*} [Fintype α] [LinearOrder β]

/-- Every real score vector admits a decreasing order, with arbitrary ties
resolved by a fixed enumeration of the finite ground set. -/
theorem exists_sorted (y : α → ℝ) :
    ∃ p : α ≃ Fin (Fintype.card α), ∀ i j, p i < p j → y j ≤ y i := by
  let r : α ↪ ℝ ×ₗ Fin (Fintype.card α) :=
    ⟨fun i => toLex (-y i, (Fintype.equivFin α) i), by
      intro i j hij
      exact (Fintype.equivFin α).injective (congrArg Prod.snd (toLex.injective hij))⟩
  let s := univ.map r
  have hcard : s.card = Fintype.card α := (card_map r).trans card_univ
  let e := (s.orderIsoOfFin hcard).symm
  let b : α → s := fun i => ⟨r i, mem_map_of_mem r (mem_univ i)⟩
  have hb : Function.Bijective b := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_coe]
    exact ⟨fun _ _ h => r.injective (congrArg Subtype.val h), hcard.symm⟩
  refine ⟨(Equiv.ofBijective b hb).trans e.toEquiv, ?_⟩
  intro i j hij
  have hr : r i < r j := (e.lt_iff_lt (x := b i) (y := b j)).mp hij
  exact neg_le_neg_iff.mp (Prod.Lex.monotone_fst _ _ hr.le)

variable [DecidableEq α] {f : Finset α → ℝ}

/-- Restricting the ground set to a prefix preserves its marginal prices. -/
theorem greedyOn_prefix (r : α ↪ β) (h : Finset α → ℝ) {S : Finset α}
    (hS : ∀ i ∈ S, ∀ j, r j < r i → j ∈ S) :
    ∑ i ∈ S, greedyOn r h univ i = h S - h ∅ := by
  calc
    _ = ∑ i ∈ S, greedyOn r h S i := by
      apply sum_congr rfl
      intro i hi
      have hprev : (univ.filter fun j => r j < r i) = S.filter (fun j => r j < r i) := by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun hlt => ⟨hS i hi j hlt, hlt⟩, And.right⟩
      simp only [greedyOn, hprev]
    _ = _ := sum_greedyOn r h S

/-- The greedy vector of any decreasing order attains the finite extension.
Submodularity is needed only to show that the vector is a base. -/
theorem greedyOn_attains (r : α ↪ β) (he : f ∅ = 0) (y : α → ℝ)
    (hr : ∀ i j, r i < r j → y j ≤ y i) :
    lovasz f y = ∑ i, y i * greedyOn r f univ i := by
  have hres (S : Finset α) (hS : ∀ i ∈ S, ∀ j, r j < r i → j ∈ S) :
      residual f (greedyOn r f univ) S = 0 := by
    rw [residual, greedyOn_prefix r f hS, he, sub_zero, sub_self]
  rw [← sub_eq_zero, ← lovasz_residual, lovasz, hres univ (by simp), mul_zero, zero_add]
  apply sum_eq_zero
  intro t _
  have hupper : ∀ i ∈ upperSet y t, ∀ j, r j < r i → j ∈ upperSet y t := by
    intro i hi j hji
    exact (mem_upperSet _ _ _).mpr (((mem_upperSet _ _ _).mp hi).trans (hr j i hji))
  rw [hres _ hupper, mul_zero]

/-- The exact maximum over permutations, including all ties. -/
theorem lovasz_isGreatest_greedy (hf : IsSubmodular f) (he : f ∅ = 0) (y : α → ℝ) :
    IsGreatest (Set.range fun p : α ≃ Fin (Fintype.card α) =>
      ∑ i, y i * greedyOn p.toEmbedding f univ i) (lovasz f y) := by
  obtain ⟨p, hp⟩ := exists_sorted y
  constructor
  · exact ⟨p, (greedyOn_attains p.toEmbedding he y hp).symm⟩
  · rintro _ ⟨r, rfl⟩
    exact dot_le_lovasz (isBase_greedyOn r.toEmbedding hf he) y

/-- The same maximum over all bases. -/
theorem lovasz_isGreatest_base (hf : IsSubmodular f) (he : f ∅ = 0) (y : α → ℝ) :
    IsGreatest {z : ℝ | ∃ g, IsBase f g ∧ z = ∑ i, y i * g i} (lovasz f y) := by
  obtain ⟨p, hp⟩ := exists_sorted y
  constructor
  · exact ⟨_, isBase_greedyOn p.toEmbedding hf he, greedyOn_attains p.toEmbedding he y hp⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact dot_le_lovasz hg y

/-- Apply the oriented comparison directly to the greedy vector of a decreasing
order at the center. No support equality is assumed. -/
theorem oriented_greedy {ι : Type*} (hf : IsSubmodular f) (he : f ∅ = 0)
    {n : ℕ} (hcard : Fintype.card α ≤ n) (q y : α → ℝ) (r : α ↪ β)
    (hr : ∀ i j, r i < r j → q j ≤ q i) (A : Finset ι) (hA : A.Nonempty) (v : ι → α → ℝ)
    (hdom : ∀ i j, |(y i - y j) - (q i - q j)| ≤ A.sup' hA (fun a => |v a i - v a j|)) :
    lovasz f y - (∑ i, y i * greedyOn r f univ i) ≤
      (n : ℝ) ^ 2 * ∑ a ∈ A, centeredWidth f q (v a) :=
  oriented hf he (isBase_greedyOn r hf he) hcard q y (greedyOn_attains r he q hr) A hA v hdom

end SFM.Greedy
