module

public import SFM.FiniteMenuRowMove

/-!
# Address cost of all affected rows
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset RestrictionAudit Local
open scoped Classical
noncomputable section

theorem union_diff {I Q : Type} [Fintype I] [DecidableEq Q] (A B : I → Finset Q)
    {M : ℝ} (h : ∀ i, ((B i \ A i).card : ℝ) ≤ M) :
    (((univ.biUnion B) \ (univ.biUnion A)).card : ℝ) ≤ Fintype.card I * M := by
  have hs : (univ.biUnion B) \ (univ.biUnion A) ⊆ univ.biUnion (fun i => B i \ A i) := by
    intro z hz
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hz
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hb
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hb,fun he => ha (mem_biUnion.mpr ⟨i,hi,he⟩)⟩⟩
  have hm := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hm
  refine hm.trans ((sum_le_sum (fun i _ => h i)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

variable {β ι κ γ η : Type} [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f : Labels β ι} {g : Labels β κ} {q : ι → ℝ} {r : κ → ℝ}
  {φ : ℕ → ι → ℝ} {ψ : ℕ → κ → ℝ} {K K' m k : ℕ}
  {R R' : ℕ → ℝ} {h h' : ℕ → ℕ} {ζ δ : ℝ} {D : Finset ι} {D' : Finset κ}
  {x y : β → ℕ} {C : Finset η} {A B : η → ℕ} {jump : ℕ}
  (P : Plan q φ K m h R ζ D δ k)
  (ρ : Labels γ β)

omit [Fintype γ] in
theorem row_price (proj : Finset ι → Finset γ) (i : Families K) (u : Rows m) :
    (P.row proj i u).card ≤ 4 * (4*h i.1) := by
  unfold row
  split
  · exact (P.canonical.addresses_card i u proj).trans
      (Nat.mul_le_mul_left _ (P.canonical.mesh_count i u))
  · simp

theorem family_price (Q : Plan r ψ K m h R ζ D' δ k)
    (hf : full f) (hg : full g) (hx : Positioned f q x ζ)
    (hy : Positioned g r y ζ) (i : Families K)
    (ht : Track f q (φ i.1) x g r (ψ i.1) y C A B)
    (hd : ∀ j ∈ C, Repair.displacement (A j) (B j) ≤ jump) :
    (Q.family (expand ρ ∘ expand g) i \ P.family (expand ρ ∘ expand f) i).card ≤
      4 * (C.card * (jump + 5*(4*h i.1))) := by
  let F := dirty C A B i.2 (h i.1) m
  have hs : Q.family (expand ρ ∘ expand g) i \ P.family (expand ρ ∘ expand f) i ⊆
      F.biUnion (Q.row (expand ρ ∘ expand g) i) := by
    intro z hz
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hz
    obtain ⟨u,hu,hb⟩ := mem_biUnion.mp hb
    refine mem_biUnion.mpr ⟨u,?_,hb⟩
    by_contra hc
    rw [← P.clean Q ρ hf hg hx hy i u ht hc] at hb
    exact ha (mem_biUnion.mpr ⟨u,hu,hb⟩)
  have hh : 0 < h i.1 := by
    by_contra! hh
    have he := (P.deck.bands _ i.1.isLt).positive
    rw [(P.deck.bands _ i.1.isLt).period, Nat.eq_zero_of_le_zero hh] at he
    simp at he
  refine (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum (fun u _ => Q.row_price _ i u)).trans ?_))
  rw [sum_const,smul_eq_mul,mul_left_comm]
  exact Nat.mul_le_mul_left _ (dirty_count C A B i.2 hh hd)

theorem sheet_price (Q : Plan r ψ K' m h' R' ζ D' δ k) (hf : full f) (hg : full g)
    (hx : Positioned f q x ζ) (hy : Positioned g r y ζ)
    (hK : K = K') (hh : h = h') (hR : R = R')
    (ht : ∀ j < K, Track f q (φ j) x g r (ψ j) y C A B)
    (hd : ∀ j ∈ C, Repair.displacement (A j) (B j) ≤ jump)
    {M : ℝ} (hm : ∀ j < K, ((4 * (C.card * (jump + 5*(4*h j))) : ℕ) : ℝ) ≤ M) :
    ((Q.sheet (expand ρ ∘ expand g) \ P.sheet (expand ρ ∘ expand f)).card : ℝ) ≤
      Fintype.card (Families K) * M := by
  subst K' R' h'
  exact union_diff _ _ (fun i =>
    (Nat.cast_le.mpr (P.family_price ρ Q hf hg hx hy i (ht _ i.1.isLt) hd)).trans
      (hm _ i.1.isLt))

end
end SFM.Sparse.Parity.Plan
