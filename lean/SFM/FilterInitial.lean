module

public import SFM.FilterProbe

/-!
# Averaging over the first unprofitable visit

The epoch can have any number of earlier profitable observations. At
the stopping time used here either there is no initial removal, or all
proposed physical experiments are unprofitable for the same ordinary
posterior. Both probabilities are averaged at the epoch birth.
-/

@[expose] public section
namespace SFM.FilterEpoch
open Finset Movement Resample Information Ticks Budget InformationCost FilterTail
open FiniteMenu RestrictionAudit
open scoped Classical
noncomputable section

variable {Ω α L ε T : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype L]
  {H : History Ω T} {s : Scale} {n C N : ℕ} {b : ℝ}
  {F : Finset (Kernels.Form (Finset α))}
  (f : Ω → Finset α → ℝ) (X : L → Ω → Bool) (erase : ε → Ω → Option ℕ)

/-- Data at a single history. The number of treated slabs, the retained
incumbent, and the addresses of the paid queries may all depend on it. -/
structure Quiet (F : Finset (Kernels.Form (Finset α))) (s : Scale) (n N : ℕ) (b : ℝ)
    (u : Stop H) (a : Ω) (ha : 0 < H.μ.p a) (initial : Ω → Prop) where
  m : ℕ
  size : (m : ℝ) ≤ s.n
  labels : Fin m → Labels α (Fin (slabSize s))
  forest : Fin m → Finset (L × L)
  history : List (Finset α)
  incumbent : Finset α
  paid : incumbent ∈ history
  tail : ∀ x, 0 < kernel H.μ u.view a x →
    (below (values labels (f x)) (f x incumbent)).card ≤ tailCap s
  edges : ∀ i, (forest i).card ≤ slabSize s
  lengths : ∀ i e, e ∈ forest i →
    let d := prob (kernel H.μ u.view a) (fun x => X e.1 x ≠ X e.2 x)
    1 / (n : ℝ)^3 ≤ d ∧ d ≤ edgeCap s
  none : ∀ hf : Local.family α (Fin (slabSize s)) ⊆ F, ∀ i,
    drop (startLaw u ha) X (records X s n N erase u) b s.n
      (fun x => planLog (f x) history (planned labels incumbent hf i)) ≤ probeAllowance s
  rule : ∀ x, 0 < kernel H.μ u.view a x → initial x →
    firstLoss X forest (fun y => values labels (f y)) (fun y => f y incumbent) x

/-- A support-restricted implication suffices for comparing probabilities. -/
theorem support_le (μ : Law Ω) (P Q : Ω → Prop) (h : ∀ x, 0 < μ.p x → P x → Q x) :
    prob μ.p P ≤ prob μ.p Q := by
  change avg μ (flag P) ≤ avg μ (flag Q)
  apply avg_mono
  intro x hx
  by_cases hp : P x
  · simp [flag, hp, h x hx hp]
  · simp only [flag, ite_eq_right hp]
    split <;> simp

variable {f X erase}

theorem Quiet.loss (F₀ : Bounds s L n C (horizon L N))
    (hf : Local.family α (Fin (slabSize s)) ⊆ F)
    (hsub : ∀ x, IsSubmodular (f x)) (hb : 0 < b)
    {u : Stop H} {a : Ω} {ha : 0 < H.μ.p a} {initial : Ω → Prop}
    (D : Quiet f X erase F s n N b u a ha initial) (hu : u.time a ≤ N) :
    2 * prob (kernel H.μ u.view a) initial ≤ s.p 1 * s.p (-31488000) := by
  have hm : (Fintype.card (Fin D.m) : ℝ) ≤ s.n := by
    rw [Fintype.card_fin]
    exact D.size
  rcases probe_or_exclude f D.labels X D.forest D.history D.incumbent erase
    F₀ u ha hu hf hsub D.paid hb hm D.tail D.edges D.lengths with
    ⟨i, hp⟩ | hsafe
  · exact (not_lt.mpr (D.none hf i) hp).elim
  · exact (mul_le_mul_of_nonneg_left
      (support_le (startLaw u ha) _ _ D.rule) (by norm_num : (0:ℝ) ≤ 2)).trans hsafe

theorem no_loss (μ : Law Ω) (P : Ω → Prop) (h : ∀ x, 0 < μ.p x → ¬P x) :
    prob μ.p P = 0 := by
  apply sum_eq_zero
  intro x _
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · simp [flag, h x hx]

/-- No activation assumption is needed when the stopped visit has no
removal. This covers death, return, and virtual failure before filtering. -/
theorem initial_loss (F₀ : Bounds s L n C (horizon L N))
    (hf : Local.family α (Fin (slabSize s)) ⊆ F)
    (hsub : ∀ x, IsSubmodular (f x)) (hb : 0 < b)
    (birth u : Stop H) {a : Ω} (ha : 0 < H.μ.p a)
    (hu : ∀ x, birth.time x ≤ u.time x) (hv : ∀ x, u.time x ≤ N)
    {initial : Ω → Prop}
    (test : ∀ x, 0 < kernel H.μ birth.view a x → ∀ hx : 0 < H.μ.p x,
      (∀ y, 0 < kernel H.μ u.view x y → ¬initial y) ∨
        Nonempty (Quiet f X erase F s n N b u x hx initial)) :
    2 * prob (kernel H.μ birth.view a) initial ≤ s.p 1 * s.p (-31488000) := by
  change 2 * prob (startLaw birth ha).p initial ≤ _
  rw [← avg_prob (startLaw birth ha) u.view, ← avg_scale]
  conv_rhs => rw [← avg_const (startLaw birth ha) (s.p 1 * s.p (-31488000))]
  apply avg_mono
  intro x hx
  have hp : 0 < H.μ.p x := by
    refine lt_of_le_of_ne (H.μ.nonneg x) fun he => hx.ne' ?_
    simp [startLaw, kernel, ← he]
  rw [kernel_at_start birth u hu ha u.view (fun _ _ _ _ _ _ => Iff.rfl) hx]
  rcases test x hx hp with h | d
  · rw [show prob (kernel H.μ u.view x) initial = 0 from no_loss (startLaw u hp) _ h,
      mul_zero]
    exact mul_nonneg (s.nn _) (s.nn _)
  · obtain ⟨D⟩ := d
    exact Quiet.loss F₀ hf hsub hb D (hv x)

end
end SFM.FilterEpoch
