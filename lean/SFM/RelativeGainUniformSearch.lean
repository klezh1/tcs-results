module

public import SFM.RelativeGainDepthCode
public import SFM.RestrictionAuditSearch

/-!
# Searching for a solver at every dimension

The only numerical parameter beyond the indexed ground set is the
universal constant. Once fixed, the query limit and plan search use
integer and rational operations. The proof of admissibility is erased.
No time bound for this search is asserted.
-/

@[expose] public section
namespace SFM.ValueTree.Affine.Search

def Uniform (C : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], Solves α (cap C (Fintype.card α))

theorem uniform_of_eventual
    (large : ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      Solves α ⌈(Fintype.card α:ℝ)^((2:ℝ)-1/1000000)⌉₊) :
    ∃ C : ℕ, 0 < C ∧ Uniform C := by
  obtain ⟨C,hC,H⟩ := uniform_bound large
  refine ⟨C,hC,?_⟩
  intro α _ _
  rw [cap_eq]
  exact H α

variable (C : ℕ) (H : Uniform C) (α : Type) [Fintype α] [DecidableEq α] [Encodable α]

def solver : {c : Code α (cap C (Fintype.card α)) // Valid c} :=
  search (H α)

theorem certified :
    let c := (solver C H α).val
    c.2.2.length = 2^c.2.1 ∧
      (∀ p ∈ c.2.2, ∀ x, ((run x (tree c.1 p)).1 : ℝ) ≤
        (C:ℝ) * (Fintype.card α:ℝ)^((2:ℝ) - 1/1000000)) ∧
      ∀ x : Finset α → ℝ, IsSubmodular x →
        (2:ℝ)/3 ≤ success (c.2.2.map (tree c.1)) x := by
  obtain ⟨hl,hq,hp⟩ := (solver C H α).property
  refine ⟨hl,?_,hp⟩
  intro p he x
  refine (Nat.cast_le.mpr (hq p he x)).trans ?_
  rw [cap_eq]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end SFM.ValueTree.Affine.Search
