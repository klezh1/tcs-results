module

public import SFM.SlabLocalMasks
public import SFM.FilterTailError

/-!
# Deterministic width samples at the public prior

One third of all masks have four times their measured width at least
the maximum width. A list hitting the largest third can be chosen for
the ordinary prior. Its exceptional mass is charged before seeing any
of the answers, together with the exceptional mass of the other slabs.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Competitor Resample Movement RestrictionAudit FilterTail
open scoped Classical
noncomputable section

variable {γ α ι σ Ω : Type} [Fintype γ] [Fintype α] [Fintype ι] [Fintype Ω]
  [DecidableEq γ] [DecidableEq α] [DecidableEq ι]
  (ρ : Labels γ α) (D : Layout α ι σ) (s : Budget.Scale)

def trials := ⌈6 * logTail s⌉₊

def third (α : Type) [Fintype α] := (Fintype.card (Finset α) + 2) / 3

theorem third_le (α : Type) [Fintype α] : third α ≤ Fintype.card (Finset α) := by
  unfold third
  omega

theorem third_lower (α : Type) [Fintype α] : Fintype.card (Finset α) ≤ 3 * third α := by
  unfold third
  omega

omit [DecidableEq α] in
theorem trial_bound : Real.exp (-((trials s : ℝ) * third α / Fintype.card (Finset α))) ≤
    Real.exp (-logTail s)^2 := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := Finset α))
  have hc : (Fintype.card (Finset α) : ℝ) ≤ 3 * third α := by exact_mod_cast third_lower α
  rw [sq,← Real.exp_add,← neg_add,Real.exp_le_exp,neg_le_neg_iff,le_div_iff₀ hn]
  refine (mul_le_mul_of_nonneg_left hc
    (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
  change (logTail s + logTail s) * (3 * third α : ℝ) ≤ _
  rw [show (logTail s + logTail s) * (3 * third α : ℝ) =
    6 * logTail s * third α by ring]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem quantile {f : Finset α → ℝ} (hf : IsSubmodular f) {Y : Finset α}
    (h : good (fun R => -cutWidth f R) (third α) Y) (X : Finset α) :
    cutWidth f X ≤ 4 * cutWidth f Y := by
  obtain ⟨Z,_,hz⟩ := exists_max_image univ (cutWidth f) univ_nonempty
  suffices cutWidth f Z ≤ 4 * cutWidth f Y from (hz X (mem_univ _)).trans this
  by_contra! hn
  have hcount := width_pilot_count hf Z (fun A => hz A (mem_univ _))
  have hsub :
      (univ.filter fun R => cutWidth f Z ≤ 4 * cutWidth f R) ⊆
        below (fun R => -cutWidth f R) (-cutWidth f Y) := by
    intro R hr
    exact mem_filter.mpr ⟨mem_univ _,neg_lt_neg (by linarith only [(mem_filter.mp hr).2,hn])⟩
  have hc := (card_le_card hsub).trans_lt h
  unfold third at hc
  omega

def Reaches (ρ : Labels γ α) (D : Layout α ι σ) (z : σ) (l : List (Finset α))
    (f : Finset γ → ℝ) : Prop :=
  ∃ Y ∈ l, ∀ X, cutWidth (slabTable ρ D z f) X ≤ 4 * cutWidth (slabTable ρ D z f) Y

variable (μ : Law Ω) (f : Ω → Finset γ → ℝ) (hf : ∀ o, IsSubmodular (f o))

include hf in
theorem draw_list (z : σ) :
    ∃ l : List (Finset α), l.length = trials s ∧
      prob μ.p (fun o => ¬ Reaches ρ D z l (f o)) ≤ Real.exp (-logTail s)^2 := by
  let v (o : Ω) (R : Finset α) := -cutWidth (slabTable ρ D z (f o)) R
  obtain ⟨l,hl,hp⟩ := choose_list μ v (third_le α) Fintype.card_pos (trials s)
  refine ⟨l,hl,le_trans ?_ (hp.trans (trial_bound s))⟩
  refine prob_mono μ.nonneg (fun o ho Y hY hgood => ho ⟨Y,hY,?_⟩)
  exact quantile (submodular _ (hf o)) hgood

variable [Fintype σ]

theorem union_prob (G : σ → Ω → Prop) :
    prob μ.p (fun o => ∃ z, G z o) ≤ ∑ z, prob μ.p (G z) := by
  unfold prob
  rw [sum_comm (s := (univ : Finset σ))]
  refine sum_le_sum fun o _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg o)
  by_cases h : ∃ z, G z o
  · obtain ⟨z,hz⟩ := h
    apply le_trans _ (single_le_sum (f := fun i => flag (G i) o)
      (fun _ _ => by unfold flag; split <;> norm_num) (mem_univ z))
    simp [flag,hz,show ∃ i, G i o from ⟨z,hz⟩]
  · simp [flag,show ∀ z, ¬G z o from not_exists.mp h]

theorem scale_trials (h : (Fintype.card σ : ℝ) ≤ s.n) :
    (Fintype.card σ : ℝ) * Real.exp (-logTail s)^2 ≤ 1 / (2 * s.n ^ 200) := by
  have hn : 0 < s.n := zero_lt_one.trans_le s.one_le
  have hu : s.n ≤ 2 * s.n ^ 200 :=
    (le_self_pow₀ s.one_le (by decide : (200 : ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)
  have h₁ : (Fintype.card σ : ℝ) * Real.exp (-logTail s) ≤ 1 := by
    refine (mul_le_mul (h.trans hu) (tail_error s) (Real.exp_pos _).le (by positivity)).trans ?_
    rw [mul_one_div,div_self (by positivity)]
  rw [sq,← mul_assoc]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le h₁).trans (tail_error s)

include hf in
theorem choose_tape (h : (Fintype.card σ : ℝ) ≤ s.n) :
    ∃ tapes : σ → List (Finset α), (∀ z, (tapes z).length = trials s) ∧
      prob μ.p (fun o => ∃ z, ¬ Reaches ρ D z (tapes z) (f o)) ≤
        1 / (2 * s.n ^ 200) := by
  choose tapes hlen hb using draw_list ρ D s μ f hf
  refine ⟨tapes,hlen,(union_prob μ (fun z o => ¬ Reaches ρ D z (tapes z) (f o))).trans ?_⟩
  refine (sum_le_sum (fun z _ => hb z)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact scale_trials s h

end
end SFM.SlabLocal
