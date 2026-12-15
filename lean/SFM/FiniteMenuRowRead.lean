module

public import SFM.FiniteMenuRow

/-!
# Local equivalence gives exactly the same four-corner addresses
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset RestrictionAudit Folds Widths Repair
open scoped Classical
noncomputable section

namespace Local

variable {β ι κ γ : Type} [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f : Labels β ι} {g : Labels β κ} {q φ : ι → ℝ} {r ψ : κ → ℝ}
  {a b c : ℝ}

omit [Fintype β] [DecidableEq β] [DecidableEq ι] in
theorem left {t : ℝ} (i : β) :
    selected (upperSet (q+φ) t) (f i) ↔ test true t (record f q φ i) := by
  unfold record
  cases f i with
  | inl p => rfl
  | inr j => exact mem_upperSet _ _ _

omit [Fintype β] [DecidableEq β] [DecidableEq ι] in
theorem right {t : ℝ} (i : β) :
    selected (Folds.above (q-φ) t) (f i) ↔ test false t (record f q φ i) := by
  unfold record
  cases f i with
  | inl p => rfl
  | inr j => exact Folds.mem_above _ _ _

theorem Agrees.masks (h : Agrees f q φ g r ψ a b c)
    (hb : ∀ i, |φ i| ≤ c) (hb' : ∀ i, |ψ i| ≤ c)
    (ρ : Labels γ β) {T : Finset ℝ} {δ : ℝ} {S : Pieces}
    (hw : Window T q φ c δ a b S) :
    readings (expand ρ ∘ expand f) (leftMask q φ S) (rightMask q φ S) =
      readings (expand ρ ∘ expand g) (leftMask r ψ S) (rightMask r ψ S) := by
  refine congrArg (fun w => (univ : Finset (Fin S.length)).biUnion w) ?_
  funext j
  obtain ⟨hl,hr,hs⟩ := window_strip hw (List.get_mem S j)
  obtain ⟨_,_,_,_,_,hm,_⟩ := hs.runs
  have h₁ : expand f (leftMask q φ S j) = expand g (leftMask r ψ S j) := by
    ext i
    rw [mem_expand,mem_expand,leftMask,leftMask,left,left]
    exact (h i).test_iff (record_valid _ _ _ hb i) (record_valid _ _ _ hb' i)
      (hl.trans_lt hm) hr
  have h₂ : expand f (rightMask q φ S j) = expand g (rightMask r ψ S j) := by
    ext i
    rw [mem_expand,mem_expand,rightMask,rightMask,right,right]
    exact (h i).test_iff (record_valid _ _ _ hb i) (record_valid _ _ _ hb' i)
      hl (hm.trans_le hr)
  simp only [four,Function.comp_apply,RestrictionAudit.expand_inter,RestrictionAudit.expand_union,h₁,h₂]

end Local

namespace Plan
open Local
variable {β ι κ γ : Type} [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f : Labels β ι} {g : Labels β κ} {q : ι → ℝ} {r : κ → ℝ}
  {φ : ℕ → ι → ℝ} {ψ : ℕ → κ → ℝ} {K m k : ℕ}
  {R : ℕ → ℝ} {h : ℕ → ℕ} {ζ δ : ℝ} {D : Finset ι} {D' : Finset κ}
  (P : Plan q φ K m h R ζ D δ k) (Q : Plan r ψ K m h R ζ D' δ k)
  (ρ : Labels γ β)

theorem row_eq (i : Families K) (u : Rows m) (hf : full f) (hg : full g)
    (he : Agrees f q (φ i.1) g r (ψ i.1) (lo (R i.1) i.2 u) (hi (R i.1) i.2 u)
      (R i.1/4)) :
    P.row (expand ρ ∘ expand f) i u = Q.row (expand ρ ∘ expand g) i u := by
  have h₁ := (P.deck.bands _ i.1.isLt).bound
  have h₂ := (Q.deck.bands _ i.1.isLt).bound
  have hs : P.canonical.strips i u = Q.canonical.strips i u :=
    congrArg shortest (he.grid hf hg h₁ h₂ _ _)
  have ht := he.masks h₁ h₂ ρ (P.canonical.valid i u)
  unfold row
  rw [show relevant q (φ i.1) (R i.1) i.2 u ↔ relevant r (ψ i.1) (R i.1) i.2 u from
    ⟨he.relevant hf,he.symm.relevant hg⟩]
  split
  · unfold addresses
    rw [← hs]
    exact ht
  · rfl

end Plan
end
end SFM.Sparse.Parity
