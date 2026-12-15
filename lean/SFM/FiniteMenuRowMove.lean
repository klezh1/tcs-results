module

public import SFM.FiniteMenuDirtyRows
public import SFM.FiniteMenuRowRead

/-!
# Clean rows of a moving survey require no calls

The agreement criterion applies to every physically relevant row.
A row beyond the range of all live positions uses no addresses.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset RestrictionAudit
open scoped Classical
noncomputable section

namespace Local
variable {β ι κ η : Type} {f : Labels β ι} {q φ : ι → ℝ}
    {g : Labels β κ} {r ψ : κ → ℝ} {a b c ζ R : ℝ} {x y : β → ℕ}
    {m h : ℕ} {p : Fin 2} {u : Rows m} {C : Finset η} {A B : η → ℕ}

def Positioned (f : Labels β ι) (q : ι → ℝ) (x : β → ℕ) (ζ : ℝ) :=
  ∀ i, (x i : ℝ)*ζ = Sum.elim (fun z => if z then (1:ℝ) else 0) q (f i)

def live (a b c : ℝ) := a < 1+c ∧ -c < b

theorem live_of (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hu : relevant q φ R p u) :
    live (lo R p u) (hi R p u) (R/4) := by
  obtain ⟨i,_,hl,hr⟩ := hu
  obtain ⟨h₁,h₂⟩ := hq i
  constructor <;> linarith

theorem Positioned.low (hx : Positioned f q x ζ) (hl : a < 1+c)
    (i : β) (hi : (x i:ℝ)*ζ+c ≤ a) : Local.low a c (record f q φ i) := by
  rw [hx i] at hi
  unfold record
  cases hf : f i with
  | inl z =>
    cases z
    · rfl
    · rw [hf] at hi
      exact (hl.not_ge hi).elim
  | inr j => rw [hf] at hi; exact hi

theorem Positioned.high (hx : Positioned f q x ζ) (hl : -c < b)
    (i : β) (hi : b ≤ (x i:ℝ)*ζ-c) : Local.high b c (record f q φ i) := by
  rw [hx i] at hi
  unfold record
  cases hf : f i with
  | inl z =>
    cases z
    · rw [hf] at hi
      change b ≤ 0-c at hi
      rw [zero_sub] at hi
      exact (hl.not_ge hi).elim
    · rfl
  | inr j => rw [hf] at hi; exact hi

def Track (f : Labels β ι) (q φ : ι → ℝ) (x : β → ℕ)
    (g : Labels β κ) (r ψ : κ → ℝ) (y : β → ℕ)
    (C : Finset η) (A B : η → ℕ) :=
  ∀ i, record f q φ i = record g r ψ i ∨
    Repair.segment (x i) (y i) ⊆ C.biUnion fun j => Repair.segment (A j) (B j)

theorem Track.agree (ht : Track f q φ x g r ψ y C A B)
    (hx : Positioned f q x ζ) (hy : Positioned g r y ζ)
    (hz : 0 < ζ) (hr : R = 4 * (h:ℝ) * ζ)
    (hc : u ∉ dirty C A B p h m) (hl : live (lo R p u) (hi R p u) (R/4)) :
    Agrees f q φ g r ψ (lo R p u) (hi R p u) (R/4) := by
  intro i
  rcases ht i with he|hm
  · exact Or.inl he
  rcases clean_real C A B p hc hm hz hr with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inr (Or.inl ⟨hx.low hl.1 i h₁,hy.low hl.1 i h₂⟩)
  · exact Or.inr (Or.inr ⟨hx.high hl.2 i h₁,hy.high hl.2 i h₂⟩)

end Local

namespace Plan
open Local
variable {β ι κ γ η : Type} [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f : Labels β ι} {g : Labels β κ} {q : ι → ℝ} {r : κ → ℝ}
  {φ : ℕ → ι → ℝ} {ψ : ℕ → κ → ℝ} {K m k : ℕ}
  {R : ℕ → ℝ} {h : ℕ → ℕ} {ζ δ : ℝ} {D : Finset ι} {D' : Finset κ}
  {x y : β → ℕ} {C : Finset η} {A B : η → ℕ}
  (P : Plan q φ K m h R ζ D δ k) (Q : Plan r ψ K m h R ζ D' δ k)
  (ρ : Labels γ β)

theorem clean (hf : full f) (hg : full g) (hx : Positioned f q x ζ)
    (hy : Positioned g r y ζ) (i : Families K) (u : Rows m)
    (ht : Track f q (φ i.1) x g r (ψ i.1) y C A B)
    (hc : u ∉ dirty C A B i.2 (h i.1) m) :
    P.row (expand ρ ∘ expand f) i u = Q.row (expand ρ ∘ expand g) i u := by
  have hp := P.deck.bands _ i.1.isLt
  have hq := Q.deck.bands _ i.1.isLt
  by_cases hl : live (lo (R i.1) i.2 u) (hi (R i.1) i.2 u) (R i.1/4)
  · exact P.row_eq Q ρ i u hf hg (ht.agree hx hy hp.tick hp.period hc hl)
  have h₁ : ¬ relevant q (φ i.1) (R i.1) i.2 u :=
    fun hu => hl (live_of (fun j => (hp.positions j).1) hu)
  have h₂ : ¬ relevant r (ψ i.1) (R i.1) i.2 u :=
    fun hu => hl (live_of (fun j => (hq.positions j).1) hu)
  simp only [row,ite_eq_right h₁,ite_eq_right h₂]

end Plan
end
end SFM.Sparse.Parity
