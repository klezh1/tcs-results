module

public import SFM.LiveProgressScores
public import SFM.BaseFieldSeparation

/-!
# Signed scores for the absolute transport test

The primary bank and rounded coordinates on one contracted support
use the same center and lifted representatives. The signed scores
stay in a fixed interval, separate the auxiliary metric and have
a common Lipschitz constant for it.
-/

@[expose] public section
namespace SFM.LiveProgress.Boost
open Finset CenterUpdate BaseField
noncomputable section

variable {χ J ι Z : Type*} [Fintype χ] {G : Geometry χ J}
  {s : Budget.Scale} {p : χ → ℝ} {lift : ι ↪ χ} {c : ι → ℝ}
  {key : J} {γ δ : ℝ} {w : Sparse.Slot (Fintype.card χ) → χ → ℝ}

def quotient (G : Geometry χ J) (key : J) (p : χ → ℝ) (γ : ℝ) (lift : ι ↪ χ) :=
  fun i j => plus G key p γ (lift i) (lift j)

omit [Fintype χ] in
theorem center_lip (G : Geometry χ J) (key : J) (p : χ → ℝ) (γ : ℝ)
    (lift : ι ↪ χ) (i j : ι) :
    |(p ∘ lift) i - (p ∘ lift) j| ≤ 16 * quotient G key p γ lift i j := by
  have h : edge G.base p (lift i) (lift j) ≤ quotient G key p γ lift i j :=
    le_max_left _ _
  simp only [edge, Function.comp_apply] at h ⊢
  linarith only [h, G.base_pseudo.nonneg (lift i) (lift j)]

structure Scores {I : Type*} (z : I → ι → ℝ) (D : ι → ι → ℝ) (C L : ℝ) : Prop where
  range : ∀ k i, -2 ≤ z k i ∧ z k i ≤ 2
  separates : ∀ i j, ∃ k, D i j ≤ C * |z k i - z k j|
  lip : ∀ k i j, |z k i - z k j| ≤ L * D i j

namespace Net
variable (P : Net G key γ δ w)
include P

theorem range (hraw : ∀ i j, G.raw i j ≤ 1) (hγ : 0 ≤ γ)
    (hγ' : γ ≤ s.p (-14911999)) (hδ : δ ≤ s.p (-96000000))
    (k : Sparse.Slot (Fintype.card χ)) (i : χ) : |w k i| ≤ 1 := by
  obtain ⟨a, ha⟩ := G.available key
  have hu := P.upper k i a
  rw [P.vanishes k a ha, sub_zero] at hu
  have hm : M G key i a ≤ 1 :=
    (Sparse.contract_le (G.available key) G.raw i a).trans (hraw i a)
  linarith only [hu, mul_le_of_le_one_right hγ hm, hγ', hδ,
    s.small (show (-14911999 : ℤ) < 0 by decide),
    s.small (show (-96000000 : ℤ) < 0 by decide)]

theorem score_input (h : Sparse.Reset s G p lift c)
    (hraw : ∀ i j, G.raw i j ≤ 1) (hq : ∀ i, 0 ≤ (p ∘ lift) i ∧ (p ∘ lift) i ≤ 1)
    (hn : (Fintype.card (Sparse.Slot (Fintype.card χ)) : ℝ) ≤ s.p 1)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ s.p (-14911999)) (hδ : δ ≤ s.p (-96000000))
    {z : Z → ι → ℝ} {L : ℝ} (hL : 2 ≤ L)
    (hz : ∀ i j, ∃ k, edge G.base p (lift i) (lift j) ≤ 4 * |z k i - z k j|)
    (hr : ∀ k i, |z k i| ≤ 1)
    (hl : ∀ k i j, |z k i - z k j| ≤ L * edge G.base p (lift i) (lift j)) :
    Scores (score (fields lift z w) (p ∘ lift)) (quotient G key p γ lift)
      (2 * distortion (Fintype.card χ)) (L + 16) := by
  have hd (i j : ι) : 0 ≤ quotient G key p γ lift i j :=
    (pseudo G key p hγ).nonneg (lift i) (lift j)
  have hL' := two_pos.le.trans hL
  refine ⟨score.range hq ?_, score.separates _ ?_ (P.separates h hn hδ hz),
    score.lip hL' hd (center_lip G key p γ lift) ?_⟩
  · rintro (k | k) i
    · exact hr k i
    · exact P.range hraw hγ hγ' hδ k (lift i)
  · linarith only [distortion_ge (Fintype.card χ)]
  · rintro (k | k) i j
    · exact (hl k i j).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hL')
    · by_cases he : i = j
      · subst j
        rw [sub_self, abs_zero]
        exact mul_nonneg hL' (hd i i)
      · exact (P.plus_lip (base_floor h key i j he) hδ k).trans
          (mul_le_mul_of_nonneg_right hL (hd i j))

end Net

variable [Fintype ι] {n : ℕ} {ζ A ε : ℝ}

omit [Fintype χ] [Fintype ι] in
theorem base_bound (h : Sparse.Reset s G p lift c) (i j : ι) (hij : i ≠ j) :
    s.p (-32000320) ≤ G.base (lift i) (lift j) := by
  have hb := h.base i j
  simp only [edge, Sparse.basal, EpochCounts.birthMetric, Sparse.pull,
    Function.comp_apply, add_left_inj] at hb
  rw [hb]
  exact ((Sparse.discount_floor s (h.distinct i j hij)).trans
    (le_add_of_nonneg_right (abs_nonneg _))).trans
      (le_add_of_nonneg_right (mul_nonneg (le_min (h.coeff i) (h.coeff j))
        (G.raw_pseudo.nonneg _ _)))

omit [Fintype χ] in
theorem primary_range {μ : ι → ι → ℝ} (B : Bank μ A ζ n) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ) (ht : span ζ n ≤ 1)
    (k : PrimarySlot (Fintype.card ι) n) (i : ι) : |primaryMap B ε q k i| ≤ 1 := by
  rcases k with _ | ⟨j,k⟩
  · rw [primaryMap, positions, abs_of_nonneg (div_nonneg (hq i).1 (by norm_num))]
    linarith only [(hq i).2]
  have hr := (B j).raw_range (span_pos hζ _).le k i
  obtain ⟨hl,hu⟩ := ramp_range he hε hζ hr.1 hr.2
  rw [primaryMap, abs_of_nonneg hl]
  exact hu.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ j.isLt)) hζ.le).trans ht)

theorem Net.primary_scores (P : Net G key γ δ w) (h : Sparse.Reset s G p lift c)
    (hraw : ∀ i j, G.raw i j ≤ 1) (hq : ∀ i, 0 ≤ (p ∘ lift) i ∧ (p ∘ lift) i ≤ 1)
    (hn : (Fintype.card (Sparse.Slot (Fintype.card χ)) : ℝ) ≤ s.p 1)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ s.p (-14911999)) (hδ : δ ≤ s.p (-96000000))
    (B : Bank (fun i j => G.base (lift i) (lift j)) A ζ n)
    (he : 0 ≤ ε) (hε : ε < 1) (hs : (n : ℝ) * ε ≤ 1 / 2)
    (hζ : 0 < ζ) (hf : ζ ≤ s.p (-32000320)) (hA : 1 ≤ A)
    (hu : ∀ i j, G.base (lift i) (lift j) ≤ span ζ n) (ht : span ζ n ≤ 1) :
    Scores (score (fields lift (primaryMap B ε (p ∘ lift)) w) (p ∘ lift))
      (quotient G key p γ lift) (2 * distortion (Fintype.card χ)) (2 * A + 1 + 16) := by
  have hf' (i j : ι) : G.base (lift i) (lift j) = 0 ∨ ζ ≤ G.base (lift i) (lift j) := by
    by_cases hij : i = j
    · subst j
      exact .inl (G.base_pseudo.self _)
    · exact .inr (hf.trans (base_bound h i j hij))
  have ha := zero_lt_one.trans_le hA
  exact P.score_input h hraw hq hn hγ hγ' hδ (by linarith only [hA])
    (fun i j => primary_separates B (p ∘ lift) hε hζ ha i j (hf' i j) (hu i j))
    (primary_range B hq he hε hζ ht)
    (fun k i j => primary_lip B (p ∘ lift) he hε hs hζ ha.le i j (hf' i j) k)

end
end SFM.LiveProgress.Boost
