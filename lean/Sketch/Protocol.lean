module

public import Sketch.Hide

/-!
The learner sees no test set until all oracle calls have been made.
The success event can depend on both the valuation and the test set.
All random choices, including any made during evaluation, are included
in a finite tape. The policy can adapt queries to the entire transcript.
-/

@[expose] public section
namespace Sketch.Lower
open Finset
open scoped Classical
noncomputable section

variable {ι α Ω : Type}

structure Learner (ι : Type) where
  ask : List ℕ → Finset ι
  read : List ℕ → Finset ι → ℚ

def transcript (p : Learner ι) (r : Finset ι → ℕ) : ℕ → List ℕ
  | 0 => []
  | q+1 => let z := transcript p r q; r (p.ask z) :: z

def Fits (p : Learner ι) (r : Finset ι → ℕ) (Q : ℕ) (D : ℚ) (S : Finset ι) : Prop :=
  let v := p.read (transcript p r Q) S
  v ≤ r S ∧ (r S : ℚ) ≤ D * v

variable [Fintype Ω] [Nonempty Ω] [Fintype α] [Nonempty α]

omit [Nonempty Ω] in
private theorem transcript_bound (p : Learner ι) (r : Finset ι → ℕ)
    (h : Ω → Finset ι → ℕ) (M : ℕ)
    (rare : ∀ X, M * (univ.filter fun l => h l X ≠ r X).card ≤ Fintype.card Ω)
    (q : ℕ) :
    M * (univ.filter fun l => transcript p (h l) q ≠ transcript p r q).card ≤
      q * Fintype.card Ω := by
  induction q with
  | zero => simp [transcript]
  | succ q ih =>
    let A := univ.filter fun l => transcript p (h l) q ≠ transcript p r q
    let X := p.ask (transcript p r q)
    let B := univ.filter fun l => h l X ≠ r X
    have hd : (univ.filter fun l =>
        transcript p (h l) (q+1) ≠ transcript p r (q+1)) ⊆ A ∪ B := by
      intro l hl
      by_cases ht : transcript p (h l) q = transcript p r q
      · apply mem_union_right
        refine mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hl).2 ?_⟩
        unfold X at he
        simp only [transcript, ht, he]
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ht⟩)
    rw [Nat.succ_mul]
    refine (Nat.mul_le_mul_left M ((card_le_card hd).trans (card_union_le A B))).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add ih (rare X)

theorem few_transcripts (P : α → Learner ι) (r : Finset ι → ℕ)
    (h : Ω → Finset ι → ℕ) {Q : ℕ} (hq : 0 < Q)
    (rare : ∀ X, 4 * Q * (univ.filter fun l => h l X ≠ r X).card ≤ Fintype.card Ω) :
    ∃ l, 3 * (univ.filter fun ω =>
      transcript (P ω) (h l) Q ≠ transcript (P ω) r Q).card < Fintype.card α := by
  let hit := fun ω l => transcript (P ω) (h l) Q ≠ transcript (P ω) r Q
  have hc : ∀ ω, 4 * (univ.filter (hit ω)).card ≤ Fintype.card Ω := by
    intro ω
    have ht := transcript_bound (P ω) r h (4*Q) rare Q
    rw [Nat.mul_comm 4 Q, Nat.mul_assoc] at ht
    exact Nat.le_of_mul_le_mul_left ht hq
  have ht := Finset.sum_le_sum (s := univ) fun ω _ => hc ω
  have hr : ∀ {β : Type} [Fintype β] (p : β → Prop) [DecidablePred p],
      4 * (univ.filter p).card = ∑ i, if p i then 4 else 0 := by
    intro β _ a _
    rw [← sum_filter]
    simp [Nat.mul_comm]
  simp_rw [hr (hit _)] at ht
  rw [sum_comm] at ht
  have hr' : ∀ l, (∑ i, if hit i l then 4 else 0) =
      4 * (univ.filter fun i => hit i l).card := fun _ => (hr _).symm
  simp_rw [hr'] at ht
  by_contra! hcontra
  have hb := Finset.sum_le_sum (s := univ) fun l _ => hcontra l
  change (∑ _ : Ω, Fintype.card α) ≤
    ∑ l, 3 * (univ.filter fun i => hit i l).card at hb
  rw [← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at ht
  rw [← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
    Nat.mul_comm (Fintype.card Ω)] at hb
  have hp := Nat.mul_pos (Fintype.card_pos (α := α)) (Fintype.card_pos (α := Ω))
  omega

def Successful (P : α → Learner ι) (r : Finset ι → ℕ) (Q : ℕ) (D : ℚ)
    (S : Finset ι) : Finset α :=
  univ.filter fun ω => Fits (P ω) r Q D S

theorem indistinguishable (P : α → Learner ι) (r : Finset ι → ℕ)
    (h : Ω → Finset ι → ℕ) (target : Ω → Finset ι)
    {Q : ℕ} (hq : 0 < Q) {D : ℚ} (hd : 0 ≤ D)
    (rare : ∀ X, 4 * Q * (univ.filter fun l => h l X ≠ r X).card ≤ Fintype.card Ω)
    (gap : ∀ l, D * h l (target l) < (r (target l) : ℚ)) :
    ∃ l, 3 * (Successful P r Q D (target l)).card < 2 * Fintype.card α ∨
      3 * (Successful P (h l) Q D (target l)).card < 2 * Fintype.card α := by
  obtain ⟨l,hl⟩ := few_transcripts P r h hq rare
  let A := Successful P r Q D (target l)
  let B := Successful P (h l) Q D (target l)
  have hsub : A ∩ B ⊆ (univ.filter fun ω =>
      transcript (P ω) (h l) Q ≠ transcript (P ω) r Q) := by
    intro ω hω
    refine mem_filter.mpr ⟨mem_univ _, fun he => ?_⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hω
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    unfold Fits at h₁ h₂
    rw [he] at h₂
    exact (not_le.mpr (gap l)) (h₁.2.trans (mul_le_mul_of_nonneg_left h₂.1 hd))
  have hc := (Nat.mul_le_mul_left 3 (card_le_card hsub)).trans_lt hl
  have hu : (A ∪ B).card ≤ Fintype.card α := card_le_univ _
  have hi := card_union_add_card_inter A B
  refine ⟨l, ?_⟩
  change 3 * A.card < 2 * Fintype.card α ∨ 3 * B.card < 2 * Fintype.card α
  omega

end
end Sketch.Lower
