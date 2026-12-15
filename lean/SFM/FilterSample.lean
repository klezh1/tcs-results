module

public import SFM.FilterTail
public import SFM.FiniteMenuLocal

/-!
# A finite tree for the preliminary slab sample

A list chosen from a birth prior is fixed before observations of the
sample. Every improvement is read as a strict comparison of previously
purchased entries. The final answer is an actual queried address, even
on tied tables.
-/

@[expose] public section
namespace SFM.FilterTail
open Finset Movement Resample FiniteMenu RestrictionAudit Kernels Transfer
open scoped Classical
noncomputable section

variable {Q A Y Z : Type} {d k : ℕ}

theorem allow_extra {B : Type} (obs : B → List Q → A) (p : Plan Q A Y d) (m : ℕ) :
    ∃ p' : Plan Q A Y (d + m), ∀ x h,
      SignOracle.finish obs x h p' = SignOracle.finish obs x h p := by
  induction p with
  | output y => exact ⟨.output y, fun _ _ => rfl⟩
  | @query d q next ih =>
    rw [Nat.succ_add]
    exact ⟨.query q (fun v => (ih v).choose),
      fun x h => (ih (obs x (q :: h))).choose_spec x (q :: h)⟩

/-- Execute a finite plan and charge both depths before using its answer. -/
theorem finish_then {B : Type} (obs : B → List Q → A)
    (p : Plan Q A Y d) (next : Y → Plan Q A Z k) :
    ∃ q : Plan Q A Z (k + d), ∀ x h, let z := SignOracle.finish obs x h p
        SignOracle.finish obs x h q = SignOracle.finish obs x z.1 (next z.2) := by
  induction p with
  | @output d y => exact allow_extra obs (next y) d
  | query q follow ih =>
    exact ⟨.query q (fun v => (ih v).choose),
      fun x h => (ih (obs x (q :: h))).choose_spec x (q :: h)⟩

def probeCost (m : ℕ) := (m + 1) * (m ^ 2 + 1) + 1

variable {α β ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {F : Finset (Form (Finset α))} (hf : Local.family α β ⊆ F)
  (ρ : ι → Labels α β)

/-- The improved incumbent compares to the original, unnormalized table. -/
def values (f : Finset α → ℝ) (i : ι) := SignBase.minValue (f ∘ expand (ρ i))

include hf in
theorem sample_plan (s : List ι) (U : Finset α) :
    ∃ p : Local.Tree F (Finset α) (probeCost (Fintype.card β) * s.length),
      ∀ (f : Finset α → ℝ) (h : List (Finset α)), IsSubmodular f → U ∈ h →
        let z := SignOracle.finish (observe F) f h p
        z.2 ∈ z.1 ∧ f z.2 ≤ f U ∧ ∀ i ∈ s, f z.2 ≤ values ρ f i := by
  induction s generalizing U with
  | nil =>
    exact ⟨.output U, fun _ _ _ hU => ⟨hU, le_rfl, by simp⟩⟩
  | cons i s ih =>
    obtain ⟨p, hp⟩ := Local.slab_test hf (ρ i) U
    let best := fun z : Finset α × Bool => if z.2 then z.1 else U
    let next := fun z => (ih (best z)).choose
    rw [List.length_cons, Nat.mul_succ]
    obtain ⟨q, hq⟩ := finish_then (observe F) p next
    refine ⟨q, fun f h hsub hU => ?_⟩
    let z := SignOracle.finish (observe F) f h p
    obtain ⟨hz, he, hb⟩ := hp f h hsub hU
    change z.2.1 ∈ z.1 at hz
    have hu := finish_contains (observe F) f h p U hU
    have hbest : best z.2 ∈ z.1 ∧ f (best z.2) ≤ f U ∧ f (best z.2) ≤ values ρ f i := by
      change f z.2.1 = values ρ f i at he
      change z.2.2 = true ↔ values ρ f i < f U at hb
      by_cases hbit : z.2.2 = true
      · rw [show best z.2 = z.2.1 by simp [best, hbit]]
        exact ⟨hz, he.trans_le (hb.mp hbit).le, he.le⟩
      · rw [show best z.2 = U by simp [best, hbit]]
        exact ⟨hu, le_rfl, le_of_not_gt (mt hb.mpr hbit)⟩
    obtain ⟨hpaid, hle, hrest⟩ := (ih (best z.2)).choose_spec f z.1 hsub hbest.1
    have hj := hq f h
    dsimp only at hj ⊢
    erw [hj]
    refine ⟨hpaid, hle.trans hbest.2.1, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | h'
    · exact hle.trans hbest.2.2
    · exact hrest j h'

variable [Fintype ι] [Fintype Ω]
    (μ : Law Ω) (f : Ω → Finset α → ℝ)

include hf in
/-- The virtual check is made once after the last sampled minimum.
The terminal query list is delivered by the tree, not by the analysis. -/
theorem sampled (hsub : ∀ a, IsSubmodular (f a)) (U : Finset α)
    {m t : ℕ} {r : ℝ} (hm : (Fintype.card ι : ℝ) * r ≤ t * (m : ℝ)) :
    ∃ d, d ≤ probeCost (Fintype.card β) * t ∧ ∃ p : Local.Tree F (Finset α) d,
      ∀ h : List (Finset α), U ∈ h →
        let z := fun a => SignOracle.finish (observe F) (f a) h p
        (∀ a, (z a).2 ∈ (z a).1 ∧ f a (z a).2 ≤ f a U) ∧
        prob μ.p (fun a => m < (below (values ρ (f a)) (f a (z a).2)).card) ≤
          Real.exp (-r) := by
  obtain ⟨s, hlen, ht⟩ := tail μ (fun a => values ρ (f a)) hm
  obtain ⟨p, hp⟩ := sample_plan hf ρ s U
  refine ⟨_, Nat.mul_le_mul_left _ hlen, p, fun h hU => ?_⟩
  exact ⟨fun a => ⟨(hp _ h (hsub a) hU).1, (hp _ h (hsub a) hU).2.1⟩,
    ht _ fun a => (hp _ h (hsub a) hU).2.2⟩

end
end SFM.FilterTail
