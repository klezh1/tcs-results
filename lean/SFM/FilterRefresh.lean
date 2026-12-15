module

public import SFM.FilterTrigger

/-!
# Counting disjoint refresh triggers

One deletion slot per epoch suffices to pay for all end-of-watch
posterior removal terms. We sum before imposing any estimate on the
total number of rejected epochs.
-/

@[expose] public section
namespace SFM.FilterTrigger

open Finset Resample Movement Information Ticks
open scoped Classical

noncomputable section

variable {Ω T ι ε : Type*} [Fintype Ω] [Fintype ι] [Fintype ε]
    {H : History Ω T} (u v : ι → Stop H) (erase : ε → Ω → Option ℕ)

def during (i : ι) (e : ε) (a : Ω) : Prop :=
  ∃ t, erase e a = some t ∧ (u i).active (v i) t a

omit [Fintype ε] in
/-- No observed value need reveal when the hidden flag first changed. -/
theorem erase_once (hs : Separate H u v) (e : ε) (a : Ω) :
    ∑ i, flag (during u v erase i e) a ≤ flag (fun x => erase e x ≠ none) a := by
  by_cases h : ∃ i, during u v erase i e a
  · obtain ⟨j, t, ht, hj⟩ := h
    rw [sum_eq_single j]
    · simp [flag, show during u v erase j e a from ⟨t, ht, hj⟩, ht]
    · intro i _ hij
      apply ite_eq_right
      rintro ⟨s, he, hi⟩
      have hst := Option.some.inj (he.symm.trans ht)
      exact hij (hs t a i j (hst ▸ hi) hj)
    · simp
  · have hn : ∀ i, ¬during u v erase i e a := not_exists.mp h
    simp only [flag, ite_eq_right (hn _), sum_const_zero]
    split <;> simp

theorem deletion_budget (hs : Separate H u v) (D : ι → Ω → Prop)
    (hd : ∀ i a, 0 < H.μ.p a → D i a → ∃ e, during u v erase i e a) :
    ∑ i, prob H.μ.p (D i) ≤ Journal.erasureMass H erase := by
  unfold Journal.erasureMass prob
  rw [sum_comm, sum_comm (s := (univ : Finset ε))]
  apply sum_le_sum
  intro a _
  rw [← mul_sum, ← mul_sum]
  rcases (H.μ.nonneg a).eq_or_lt with ha | ha
  · simp [← ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  calc
    _ ≤ ∑ i, ∑ e, flag (during u v erase i e) a := by
      refine sum_le_sum fun i _ => ?_
      have hn : ∀ e ∈ (univ : Finset ε), 0 ≤ flag (during u v erase i e) a :=
        fun _ _ => by unfold flag; split <;> simp
      by_cases h : D i a
      · obtain ⟨e, he⟩ := hd i a ha h
        simpa only [flag, ite_eq_left h, ite_eq_left he] using single_le_sum hn (mem_univ e)
      · rw [flag, ite_eq_right h]
        exact sum_nonneg hn
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun e _ => erase_once u v erase hs e a

variable {L U : Type*} [Fintype L] [Fintype U] {X : L → Ω → Bool}
    {N : ℕ} (d : U → ℝ) (J : ∀ l, Journal H X N (d l))

theorem refresh {b n C γ h : ℝ}
    (hd : ∀ l, 0 < d l) (hb : 0 < b) (hn : 0 < n) (hC : 0 ≤ C)
    (hγ : 0 < γ) (hh : 0 < h) (hs : h ≤ 1)
    (hu : ∀ i x, (u i).time x ≤ (v i).time x) (sep : Separate H u v)
    (Tg D : ι → Ω → Prop)
    (hep : ∀ i a, 0 < H.μ.p a → D i a → ∃ e, during u v erase i e a)
    (ht : ∀ i a, 0 < H.μ.p a → Tg i a →
      Nonempty (Trigger d J (u i) (v i) a (D i) C γ h)) :
    ∑ i, prob H.μ.p (Tg i) ≤
      (36 * C / h ^ 2) * ∑ i, avg H.μ (Journal.comparison d J b n (u i) (v i)) +
      (2 / (h * γ)) * Journal.erasureMass H erase := by
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (deletion_budget u v erase sep D hep) (show 0 ≤ 2 / (h * γ) by positivity)))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← avg_prob H.μ (v i).view (D i), ← avg_scale, ← avg_scale, ← avg_add]
  refine avg_mono H.μ ?_
  intro a ha
  by_cases hT : Tg i a
  · rw [flag, ite_eq_left hT]
    obtain ⟨q⟩ := ht i a ha hT
    exact watch_trigger d J hd (u i) (v i) (hu i) ha hb hn hC hγ hh hs q
  · rw [flag, ite_eq_right hT]
    exact add_nonneg
      (mul_nonneg (by positivity) (comparison_nonneg d J hd _ _ (hu i) ha hb hn))
      (mul_nonneg (by positivity) (prob_nonneg (kernel_nonneg _ _ _) _))

/-- Here each interval starts on a live visit. Its terminal trigger may
refer to any one event or orientation. Inactive intervals can be empty. -/
theorem refresh_journal {δ r b n C γ h : ℝ}
    (hd : ∀ l, 0 < d l) (hb : 0 < b) (hn : 0 < n) (hC : 0 ≤ C)
    (hγ : 0 < γ) (hh : 0 < h) (hs : h ≤ 1)
    (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : ∀ l a, 0 < H.μ.p a → Crossing.History univ ((J l).edges a N))
    (hf : ∀ l t, t < N → ∀ a, (J l).erased t a → r ≤ d l ∧ ∃ e, erase e a = some t)
    (hu : ∀ i x, (u i).time x ≤ (v i).time x) (hv : ∀ i a, (v i).time a ≤ N)
    (sep : Separate H u v) (Tg D : ι → Ω → Prop)
    (hep : ∀ i a, 0 < H.μ.p a → D i a → ∃ e, during u v erase i e a)
    (ht : ∀ i a, 0 < H.μ.p a → Tg i a →
      Nonempty (Trigger d J (u i) (v i) a (D i) C γ h)) :
    ∑ i, prob H.μ.p (Tg i) ≤
      (36 * C / h ^ 2) * ((∑ l, ((N * (2 * δ)) / d l +
        Real.log (1/δ) * (Journal.size L + Journal.erasureMass H erase / r))) +
        (Fintype.card L : ℝ)^2 / n) +
      (2 / (h * γ)) * Journal.erasureMass H erase :=
  (refresh u v erase d J hd hb hn hC hγ hh hs hu sep Tg D hep ht).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (Journal.combined erase d J hd hr hn hb hδ hδ' he hf u v hu hv sep)
      (by positivity)) le_rfl)

end
end SFM.FilterTrigger
