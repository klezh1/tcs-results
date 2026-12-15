module

public import SFM.FilterInitial
public import SFM.FilterFeedback

/-!
# Rejection cost over the entire run

The start probability and the rejection probability of each ordinal
refer to the same law. All paths that die before the first removal may
use the empty case. A surviving epoch supplies the actual selection and
registration data, without a prior estimate for their counts.
-/

@[expose] public section
namespace SFM.FilterEpoch
open Finset Movement Resample Information Ticks Budget InformationCost FilterTail
open FiniteMenu RestrictionAudit EpochCounts
open scoped Classical
noncomputable section

variable {Ω α L ε T : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype L]
  {H : History Ω T} {s : Scale} {n C N : ℕ} {b : ℝ}
  {F : Finset (Kernels.Form (Finset α))}
  (f : Ω → Finset α → ℝ) (X : L → Ω → Bool) (z : Bool → L)
  (erase : ε → Ω → Option ℕ)

/-- An attempted epoch on a positive birth fiber. We keep indices finite
but let the sizes of the three slot sets depend on the starting history. -/
structure Attempt (F : Finset (Kernels.Form (Finset α))) (s : Scale)
    (n N : ℕ) (b : ℝ) (e : ε) (birth : Stop H) (a : Ω) (ha : 0 < H.μ.p a) where
  passed : ∀ x, 0 < kernel H.μ birth.view a x → ¬ FilterBirth.fails H X z s n (birth.time a) x
  first : Stop H
  after : ∀ x, birth.time x ≤ first.time x
  horizon : ∀ x, first.time x ≤ N
  initial : Ω → Prop
  test : ∀ x, 0 < kernel H.μ birth.view a x → ∀ hx : 0 < H.μ.p x,
    (∀ y, 0 < kernel H.μ first.view x y → ¬initial y) ∨
      Nonempty (Quiet f X erase F s n N b first x hx initial)
  covers : ℕ
  additions : ℕ
  inserts : ℕ
  cover : Cover (startLaw birth ha) X (Fin covers) (ℕ × T) (fun x => erase e x ≠ none)
  separate : ∀ i, 1 / (n : ℝ)^3 ≤ born (startLaw birth ha) X (cover.edge i)
  merge : Merges cover (Fin additions) s
  regions : ∀ l : InformationCost.Levels n, Region cover (Fin additions) (Fin inserts) (unit l)
  cause : Caused cover merge regions initial

variable {f X z erase}

theorem Attempt.loss (F₀ : Bounds s L n C (InformationCost.horizon L N))
    (hf : Local.family α (Fin (slabSize s)) ⊆ F)
    (hsub : ∀ x, IsSubmodular (f x)) (hb : 0 < b)
    {birth : Stop H} {a : Ω} {ha : 0 < H.μ.p a} {e : ε}
    (A : Attempt f X z erase F s n N b e birth a ha) :
    prob (kernel H.μ birth.view a) (fun x => erase e x ≠ none) ≤
      s.p 1 * s.p (-31488000) := by
  have hv := FilterBirth.at_birth H X z birth ha A.passed
  exact (subsequent A.cover A.merge A.regions F₀ hv A.separate A.cause).trans
    (initial_loss F₀ hf hsub hb birth A.first ha A.after A.horizon A.test)

variable [Fintype ε] (birth : ε → Stop H) (start : ε → Ω → Prop)

/-- An epoch can begin and later make no removals at all. This includes
an interrupted batch at a budget stop. -/
structure Starts (f : Ω → Finset α → ℝ) (X : L → Ω → Bool) (z : Bool → L)
    (erase : ε → Ω → Option ℕ) (F : Finset (Kernels.Form (Finset α)))
    (s : Scale) (n N : ℕ) (b : ℝ) : Prop where
  known : ∀ e a x, (birth e).view a = (birth e).view x → (start e a ↔ start e x)
  earlier : ∀ e a, 0 < H.μ.p a → erase e a ≠ none → start e a
  run : ∀ e a, ∀ ha : 0 < H.μ.p a, start e a →
    (∀ x, 0 < kernel H.μ (birth e).view a x → erase e x = none) ∨
      Nonempty (Attempt f X z erase F s n N b e (birth e) a ha)

theorem total_loss (F₀ : Bounds s L n C (InformationCost.horizon L N))
    (hf : Local.family α (Fin (slabSize s)) ⊆ F)
    (hsub : ∀ x, IsSubmodular (f x)) (hb : 0 < b)
    (B : Starts birth start f X z erase F s n N b) :
    removed H.μ (fun e x => erase e x ≠ none) ≤
      s.p 1 * s.p (-31488000) * (∑ e, prob H.μ.p (start e)) := by
  let S : Epoch.Selections Ω ε (ℕ × T) := ⟨fun e => (birth e).view, start, B.known⟩
  let lost := fun e x => erase e x ≠ none
  have h : removed H.μ lost ≤ S.risk H.μ lost := by
    apply sum_le_sum
    intro e _
    exact support_le H.μ _ _ fun x hx he => ⟨B.earlier e x hx he, he⟩
  refine h.trans ?_
  change S.risk H.μ lost ≤ _ * (∑ e, prob H.μ.p (S.active e))
  rw [← S.count_eq]
  apply S.upper
  intro e a ha hs
  rcases B.run e a ha hs with h₀ | h₀
  · have he : prob (kernel H.μ (birth e).view a) (lost e) = 0 :=
      no_loss (startLaw _ ha) _ fun x hx h => h (h₀ x hx)
    exact he.trans_le (mul_nonneg (s.nn _) (s.nn _))
  · obtain ⟨A⟩ := h₀
    exact A.loss F₀ hf hsub hb

/-- The start account is the sole other input of the feedback cycle. -/
theorem cycle (F₀ : Bounds s L n C (InformationCost.horizon L N))
    (hf : Local.family α (Fin (slabSize s)) ⊆ F)
    (hsub : ∀ x, IsSubmodular (f x)) (hb : 0 < b)
    (B : Starts birth start f X z erase F s n N b)
    (starts : (∑ e, prob H.μ.p (start e)) ≤ s.p 1 *
      (s.p 32000024 + s.p 31360000 * removed H.μ (fun e x => erase e x ≠ none))) :
    Feedback s (∑ e, prob H.μ.p (start e)) (removed H.μ (fun e x => erase e x ≠ none)) :=
  ⟨starts, total_loss birth start F₀ hf hsub hb B,
    sum_nonneg fun _ _ => prob_nonneg H.μ.nonneg _, removed_nn H.μ _⟩

end
end SFM.FilterEpoch
