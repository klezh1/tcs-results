module

public import SFM.SparsePaid

/-!
# A canonical strip partition with no dependence on atom names

Minimize the number of strips among all subdivisions satisfying the
window predicate. The arbitrary choice among minimizers is a function
of that predicate alone. Thus equal breakpoints suffice even when the
two active sets and the multiplicities of individual scores differ.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset Folds
open scoped Classical
noncomputable section

abbrev Pieces := List (ℝ × ℝ)

def shortest (p : Pieces → Prop) : Pieces :=
  if e : ∃ n : ℕ, ∃ S, p S ∧ List.length S = n then
    Classical.choose (Nat.find_spec e)
  else []

theorem shortest_spec {p : Pieces → Prop} {S : Pieces} (h : p S) :
    p (shortest p) ∧ (shortest p).length ≤ S.length := by
  have e : ∃ n : ℕ, ∃ S, p S ∧ List.length S = n := ⟨_,_,h,rfl⟩
  rw [shortest,dite_eq_left e]
  obtain ⟨hm,hl⟩ := Classical.choose_spec (Nat.find_spec e)
  exact ⟨hm,hl.trans_le (Nat.find_min' e ⟨S,h,rfl⟩)⟩

namespace Plan

variable {ι : Type*} {q : ι → ℝ} {φ : ℕ → ι → ℝ} {K m k : ℕ}
  {R : ℕ → ℝ} {h : ℕ → ℕ} {ζ δ : ℝ} {D : Finset ι}
  (P : Plan q φ K m h R ζ D δ k)

def canonical : Plan q φ K m h R ζ D δ k where
  deck := P.deck
  strips i j := shortest (Window (points m (h i.1) (R i.1) ζ) q (φ i.1) (R i.1/4)
    δ (lo (R i.1) i.2 j) (hi (R i.1) i.2 j))
  valid i j := (shortest_spec (P.valid i j)).1
  length i j := (shortest_spec (P.valid i j)).2.trans (P.length i j)

end Plan

variable {ι κ : Type*} {q φ : ι → ℝ} {q' φ' : κ → ℝ}
  {R : Finset ℝ} {c δ a b : ℝ} {S : Pieces}

theorem move (h : Window R q φ c δ a b S) (hb : ∀ i, |φ' i| ≤ c)
    (hs : ∀ i, (∃ j, q' i = q j ∧ φ' i = φ j) ∨ q' i+c ≤ a ∨ b ≤ q' i-c) :
    Window R q' φ' c δ a b S := by
  induction h with
  | run hr hS =>
    refine .run ⟨hr.span,hb,?_⟩ hS
    intro i
    rcases hs i with ⟨j,hq,hφ⟩ | h₁ | h₂
    · rw [hq,hφ]
      exact hr.fixed j
    · right
      exact ⟨Or.inl (by linarith only [h₁,(abs_le.mp (hb i)).2]),
        Or.inl (by linarith only [h₁,(abs_le.mp (hb i)).1])⟩
    · right
      exact ⟨Or.inr (by linarith only [h₂,(abs_le.mp (hb i)).1]),
        Or.inr (by linarith only [h₂,(abs_le.mp (hb i)).2])⟩
  | join l r ihl ihr =>
    refine .join (ihl ?_) (ihr ?_)
    · intro i
      exact (hs i).imp_right fun h => h.imp_right fun h' => r.le.trans h'
    · intro i
      exact (hs i).imp_right fun h => h.imp_left fun h' => h'.trans l.le

end
end SFM.Sparse.Parity
