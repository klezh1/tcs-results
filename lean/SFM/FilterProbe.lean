module

public import SFM.FilterChoice
public import SFM.FiniteMenuBind
public import SFM.InformationCostHistory

/-!
# Choosing a physical experiment at an ordinary visit

The tests below are exact local restrictions, with a single comparison
against a previously queried incumbent. A test is charged on its full
sign transcript, even when the last comparison is uninformative. Graph
coverage on a positive history is supplied by the canonical journals.
-/

@[expose] public section
namespace SFM.FilterTail
open Finset Movement Resample FiniteMenu RestrictionAudit Transfer Budget InformationCost
open Information Ticks
open scoped Classical
noncomputable section

variable {α Ω ι L : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype ι] [Fintype L]
  {s : Scale} {n C N : ℕ}
  {F : Finset (Kernels.Form (Finset α))}
  (f : Ω → Finset α → ℝ)
  (ρ : ι → Labels α (Fin (slabSize s)))
  (X : L → Ω → Bool) (forest : ι → Finset (L × L))
  (h : List (Finset α)) (U : Finset α)

/-- Each test buys its minimizer and identifies strict improvement. -/
def Probe (i : ι) (t : Local.Tree F (Finset α × Bool) (probeCost (slabSize s))) : Prop :=
  ∀ a, let z := SignOracle.finish (observe F) (f a) h t
       z.2.1 ∈ z.1 ∧ f a z.2.1 = values ρ (f a) i ∧
         (z.2.2 = true ↔ values ρ (f a) i < f a U)

omit [Fintype Ω] [Fintype ι] in
theorem plan_exists (hf : Local.family α (Fin (slabSize s)) ⊆ F) (i : ι) :
    ∃ t : Local.Tree F (Finset α × Bool) (probeCost (slabSize s)),
      ∀ g : Finset α → ℝ, ∀ l, IsSubmodular g → U ∈ l →
        let z := SignOracle.finish (observe F) g l t
        z.2.1 ∈ z.1 ∧ g z.2.1 = values ρ g i ∧
          (z.2.2 = true ↔ values ρ g i < g U) := by
  have ht := Local.slab_test hf (ρ i) U
  rw [Fintype.card_fin] at ht
  exact ht

/-- Fix a single test before examining the posterior. -/
def planned (hf : Local.family α (Fin (slabSize s)) ⊆ F) (i : ι) :=
  (plan_exists ρ U hf i).choose

omit [Fintype Ω] [Fintype ι] in
theorem has_probe (hf : Local.family α (Fin (slabSize s)) ⊆ F)
    (hsub : ∀ a, IsSubmodular (f a)) (hU : U ∈ h) (i : ι) :
    Probe f ρ h U i (planned ρ U hf i) :=
  fun a => (plan_exists ρ U hf i).choose_spec (f a) h (hsub a) hU

omit [DecidableEq α] [Fintype Ω] [Fintype ι] in
theorem compares {i : ι} {t : Local.Tree F (Finset α × Bool) (probeCost (slabSize s))}
    (ht : Probe f ρ h U i t) {a a' : Ω} (he : planLog (f a) h t = planLog (f a') h t) :
    values ρ (f a) i < f a U ↔ values ρ (f a') i < f a' U := by
  rw [← (ht a).2.2, ← (ht a').2.2, planLog_determines t he]

variable {T ε : Type*} {H : History Ω T} (erase : ε → Ω → Option ℕ)

/-- The no-merge rule ensures a positive distance of at least 1/n³ for
every tested forest edge. We need no lower bound for unrelated edges. -/
theorem probe_or_exclude (F₀ : Bounds s L n C (horizon L N))
    (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a) (hu : u.time a ≤ N)
    (hf : Local.family α (Fin (slabSize s)) ⊆ F)
    (hsub : ∀ x, IsSubmodular (f x)) (hU : U ∈ h)
    {b : ℝ} (hb : 0 < b) (hM : (Fintype.card ι : ℝ) ≤ s.n)
    (htail : ∀ x, 0 < kernel H.μ u.view a x →
      (below (values ρ (f x)) (f x U)).card ≤ tailCap s)
    (hK : ∀ i, (forest i).card ≤ slabSize s)
    (hE : ∀ i e, e ∈ forest i →
      let d := prob (kernel H.μ u.view a) (fun x => X e.1 x ≠ X e.2 x)
      1 / (n : ℝ)^3 ≤ d ∧ d ≤ edgeCap s) :
    (∃ i, probeAllowance s <
        drop (startLaw u ha) X (records X s n N erase u) b s.n
          (fun x => planLog (f x) h (planned ρ U hf i))) ∨
    2 * prob (kernel H.μ u.view a) (firstLoss X forest
      (fun x => values ρ (f x)) (fun x => f x U)) ≤ s.p 1 * s.p (-31488000) := by
  let t := planned ρ U hf
  have ht := has_probe f ρ h U hf hsub hU
  have hc : ∀ i e, e ∈ forest i →
      gap (fun _ => True) (X e.1) (X e.2) (startLaw u ha).p ≤ edgeCap s ∧
      RelativeGain.LocalCover (startLaw u ha) (records X s n N erase u)
        (fun _ => True) (X e.1) (X e.2) 2 := by
    intro i e he
    obtain ⟨h₁, h₂⟩ := hE i e he
    constructor
    · rw [gap_eq]
      simpa only [startLaw, true_and] using h₂
    rw [← lift_start L u ha]
    apply RelativeGain.ordinary_cover unit (books H X s n N erase) unit_pos (lift L u) ha
      _ (decoder _ _ _ _ _ _ _ a) (n := n) (fun _ => round_up F₀.positive)
    · rw [lift_row]
      exact h₁
    · exact stamp_le L hu
  exact test_or_filter (startLaw u ha) X (records X s n N erase u) forest
    (fun x => values ρ (f x)) (fun x => f x U) F₀ hb hM htail hK hc
    (fun i x => planLog (f x) h (t i)) (fun i _ _ => compares f ρ h U (ht i))

end
end SFM.FilterTail
