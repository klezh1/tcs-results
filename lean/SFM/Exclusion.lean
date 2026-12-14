module

public import SFM.Movement

/-!
# Charging the one-time exclusion to separate slab tests

The tests below all start at the same history. The algorithm may use the
gain of each individual test in the proof even when none is executed.
The transcript for slab s determines whether its minimum improves the
current incumbent. We bound the chance that some improving slab has a
tree edge on which the optimum bits differ. No independence between
these tests, slabs, prices, or bits is needed.
-/

@[expose] public section
namespace SFM.Exclusion
open Finset SFM.Resample SFM.Movement
open scoped Classical
noncomputable section

variable {Ω ι ε T L : Type*} [Fintype Ω]
  (μ : Law Ω) (τ : Ω → T) {Z : L → Type*} [Fintype L] [∀ l, Fintype (Z l)]
  (R : Records Ω L Z)

theorem union_le {α : Type*} (S : Finset α) (E : α → Ω → Prop) :
    prob μ.p (fun a => ∃ i ∈ S, E i a) ≤ ∑ i ∈ S, prob μ.p (E i) := by
  unfold prob
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro a _
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg a)
  have hn : ∀ i ∈ S, 0 ≤ flag (E i) a := fun i _ => by unfold flag; split <;> simp
  by_cases hit : ∃ i ∈ S, E i a
  · rw [flag, ite_eq_left hit]
    obtain ⟨i, hi, he⟩ := hit
    simpa only [flag, ite_eq_left he] using single_le_sum hn hi
  · rw [flag, ite_eq_right hit]
    exact sum_nonneg hn

private theorem rate_le {j : ℝ} (hj : 0 ≤ j) :
    1 + 2 * rate (2 * j) ≤ 8 * (1 + j) := by
  unfold rate
  nlinarith [sq_nonneg (Real.sqrt (2 * j) - 1), Real.sq_sqrt (show 0 ≤ 2 * j by linarith)]

/-- The two orientations are encoded in the records at a scale no larger
than twice the ordinary mismatch probability. Conditioning on the transcript
also reveals affordability of the slab through an exact value comparison. -/
theorem selected_edge (E : Ω → Prop) (x y : Ω → Bool) {D : ℝ}
    (hD : gap (fun _ => True) x y μ.p ≤ D)
    (hE : ∀ a b, τ a = τ b → (E a ↔ E b))
    (hc : Covered μ R (fun _ => True) x y 2) :
    prob μ.p (fun a => E a ∧ x a ≠ y a) ≤
      8 * D * (prob μ.p E + avg μ (spent μ τ R)) := by
  have h0 := gap_nonneg (fun _ => True) x y μ.nonneg
  have hd := h0.trans hD
  let F := fun a => E a ∧ x a ≠ y a
  rw [← avg_prob μ τ F, show prob μ.p E = avg μ (flag E) from rfl,
    ← avg_add, ← avg_scale]
  apply avg_mono
  intro a _
  have hj := spent_nonneg μ τ R a
  by_cases ha : E a
  · have h₁ : prob (kernel μ τ a) F ≤ gap (fun _ => True) x y (kernel μ τ a) := by
      rw [gap_eq]
      exact prob_mono (kernel_nonneg μ τ a) (fun _ h => ⟨trivial, h.2⟩)
    have hm := gap_contrast_motion μ τ R (fun _ => True) x y
      (le_refl (spent μ τ R a)) hc
    have h₂ : gap (fun _ => True) x y (kernel μ τ a) ≤
        gap (fun _ => True) x y μ.p * (1 + 2 * rate (2 * spent μ τ R a)) := by
      linarith [le_abs_self (gap (fun _ => True) x y (kernel μ τ a) -
        gap (fun _ => True) x y μ.p), abs_nonneg
          (contrast (fun _ => True) x y (kernel μ τ a) - contrast (fun _ => True) x y μ.p)]
    rw [flag, ite_eq_left ha]
    refine h₁.trans (h₂.trans ?_)
    have h₃ := mul_le_mul_of_nonneg_left (rate_le hj) h0
    refine h₃.trans ?_
    rw [← mul_assoc, mul_comm _ (8:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD (by norm_num)) (by linarith)
  · have hz : prob (kernel μ τ a) F = 0 := by
      unfold prob
      apply sum_eq_zero
      intro b _
      by_cases he : τ b = τ a
      · have hn : ¬ E b := fun h => ha ((hE b a he).mp h)
        simp [F, flag, hn]
      · simp [kernel, he]
    rw [hz, flag, ite_eq_right ha, zero_add]
    exact mul_nonneg (mul_nonneg (by norm_num) hd) hj

/-- Sum the event probabilities on a common prior. -/
theorem sum_prob_le (S : Finset ι) (E : ι → Ω → Prop) {m : ℝ}
    (ht : ∀ a, 0 < μ.p a → ∑ i ∈ S, flag (E i) a ≤ m) :
    ∑ i ∈ S, prob μ.p (E i) ≤ m := by
  unfold prob
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact (avg_mono μ (f := fun a => ∑ i ∈ S, flag (E i) a) (g := fun _ => m) ht).trans_eq
    (avg_const μ m)

/-- At the first check without a profitable slab probe, each probe has
expected information cost at most η. At most m slabs improve the incumbent
on any one input. K bounds the number of tree edges in a slab. -/
theorem initial_removal (S : Finset ι) (E : ι → Ω → Prop)
    (edges : ι → Finset ε) (x y : ε → Ω → Bool) (test : ι → Ω → T)
    {m η K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (ht : ∀ a, 0 < μ.p a → ∑ i ∈ S, flag (E i) a ≤ m)
    (hc : ∀ i ∈ S, ((edges i).card : ℝ) ≤ K)
    (he : ∀ i ∈ S, ∀ e ∈ edges i,
      gap (fun _ => True) (x e) (y e) μ.p ≤ D ∧
      Covered μ R (fun _ => True) (x e) (y e) 2)
    (ho : ∀ i ∈ S, ∀ a b, test i a = test i b → (E i a ↔ E i b))
    (hi : ∀ i ∈ S, avg μ (spent μ (test i) R) ≤ η) :
    prob μ.p (fun a => ∃ i ∈ S, ∃ e ∈ edges i, E i a ∧ x e a ≠ y e a) ≤
      K * (8 * D) * (m + (S.card : ℝ) * η) := by
  refine (union_le μ S (fun i a => ∃ e ∈ edges i, E i a ∧ x e a ≠ y e a)).trans ?_
  have h₁ : 0 ≤ 8 * D := mul_nonneg (by norm_num) hD
  calc
    _ ≤ ∑ i ∈ S, K * (8 * D) * (prob μ.p (E i) + η) := by
      refine sum_le_sum fun i hi' => ?_
      have h₂ := hi i hi'
      have h₃ : 0 ≤ η := (avg_nonneg μ (spent_nonneg μ (test i) R)).trans h₂
      have h₄ : 0 ≤ prob μ.p (E i) + η := add_nonneg (prob_nonneg μ.nonneg _) h₃
      refine (union_le μ (edges i) (fun e a => E i a ∧ x e a ≠ y e a)).trans ?_
      calc
        _ ≤ ∑ _e ∈ edges i, 8 * D * (prob μ.p (E i) + η) := by
          refine sum_le_sum fun e he' => ?_
          obtain ⟨hd, hv⟩ := he i hi' e he'
          exact (selected_edge μ (test i) R (E i) (x e) (y e) hd (ho i hi') hv).trans
            (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) h₂) h₁)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc i hi') h₁) h₄
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (sum_prob_le μ S E ht) (le_refl _)) (mul_nonneg hK h₁)

end
end SFM.Exclusion
