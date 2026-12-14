module

public import SFM.Exclusion

/-!
# Adaptive exclusions at one epoch

Take the ordinary distribution conditional on birth. A slot can be indexed
by a time and an edge, or by an ordinal insertion and the chosen edge.
Only its activation must be determined by the transcript at selection.
The event being counted may be hidden. This permits a different stopped
transcript in every slot.

The same finite conditioning argument gives both the expected size of the
cover of exceptional pairs and the number of times the crossing matching
needs a replacement. No independence is imposed between any two slots.
-/

@[expose] public section
namespace SFM.Epoch
open Finset Resample Movement
open scoped Classical
noncomputable section
variable {Ω ι T : Type*} [Fintype Ω]

structure Selections (Ω ι T : Type*) where
  view : ι → Ω → T
  active : ι → Ω → Prop
  publicChoice : ∀ i a b, view i a = view i b → (active i a ↔ active i b)

namespace Selections
variable (S : Selections Ω ι T) (μ : Law Ω)

def hit (E : ι → Ω → Prop) (i : ι) (a : Ω) := S.active i a ∧ E i a

theorem conditional_hit (E : ι → Ω → Prop) (i : ι) (a : Ω) :
    prob (kernel μ (S.view i) a) (S.hit E i) =
    flag (S.active i) a * prob (kernel μ (S.view i) a) (E i) := by
  unfold prob
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : S.view i b = S.view i a
  · have he := S.publicChoice i b a h
    by_cases hp : S.active i a <;> simp [flag, hit, he, hp]
  · simp [kernel, h]

variable [Fintype ι]
def tally (a : Ω) := ∑ i, flag (S.active i) a
def count := avg μ S.tally
def risk (E : ι → Ω → Prop) := ∑ i, prob μ.p (S.hit E i)

theorem count_nonneg : 0 ≤ S.count μ :=
  avg_nonneg μ (fun _ => sum_nonneg fun _ _ => by unfold flag; split <;> simp)

theorem count_eq : S.count μ = ∑ i, prob μ.p (S.active i) := by
  simp only [count, avg, tally, prob, mul_sum]
  rw [sum_comm]

theorem risk_eq (E : ι → Ω → Prop) :
    S.risk μ E = avg μ (fun a => ∑ i, flag (S.hit E i) a) := by
  simp only [risk, avg, prob, mul_sum]
  rw [sum_comm]

theorem lower (E : ι → Ω → Prop) {r : ℝ}
    (h : ∀ i a, 0 < μ.p a → S.active i a → r ≤ prob (kernel μ (S.view i) a) (E i)) :
    r * S.count μ ≤ S.risk μ E := by
  rw [count_eq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  change r * avg μ (flag (S.active i)) ≤ prob μ.p _
  rw [← avg_prob μ (S.view i), ← avg_scale]
  apply avg_mono
  intro a ha
  rw [S.conditional_hit]
  by_cases hs : S.active i a
  · simpa [flag, hs] using h i a ha hs
  · simp [flag, hs]

theorem upper (E : ι → Ω → Prop) {r : ℝ}
    (h : ∀ i a, 0 < μ.p a → S.active i a → prob (kernel μ (S.view i) a) (E i) ≤ r) :
    S.risk μ E ≤ r * S.count μ := by
  rw [count_eq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  change prob μ.p _ ≤ r * avg μ (flag (S.active i))
  rw [← avg_prob μ (S.view i), ← avg_scale]
  apply avg_mono
  intro a ha
  rw [S.conditional_hit]
  by_cases hs : S.active i a
  · simpa [flag, hs] using h i a ha hs
  · simp [flag, hs]

/-- A selected disagreement on a deleted world remains a disagreement
on a terminally deleted world. The matching guarantee is needed only
on the realized path, also when the last selection ends the epoch. -/
theorem removed_risk (D G : ι → Ω → Prop) (lost : Ω → Prop) {B : ℝ}
    (hborn : ∀ a, 0 < μ.p a → ∑ i, flag (S.hit D i) a ≤ B)
    (hgone : ∀ i a, S.active i a → ¬G i a → lost a) :
    S.risk μ (fun i a => D i a ∧ ¬G i a) ≤ B * prob μ.p lost := by
  rw [risk_eq]
  change _ ≤ B * avg μ (flag lost)
  rw [← avg_scale]
  apply avg_mono
  intro a ha
  by_cases h : lost a
  · rw [flag, ite_eq_left h, mul_one]
    refine le_trans (sum_le_sum fun i _ => ?_) (hborn a ha)
    by_cases hs : S.active i a <;> by_cases hd : D i a <;> by_cases hg : G i a <;>
      simp [flag, hit, hg, hs, hd]
  · rw [flag, ite_eq_right h, mul_zero]
    exact le_of_eq (sum_eq_zero fun i _ =>
      ite_eq_right fun e => h (hgone i a e.1 e.2.2))

/-- The tests are at one birth-distance scale (v/2,v]. Parameter C
already includes the factor n in the birth matching guarantee. -/
theorem exceptional (D G : ι → Ω → Prop) (lost : Ω → Prop) (d : ι → ℝ) {v C : ℝ}
    (hv : 0 < v) (hd : ∀ i, v / 2 ≤ d i)
    (hborn : ∀ a, 0 < μ.p a → ∑ i, flag (S.hit D i) a ≤ C * v)
    (hgone : ∀ i a, S.active i a → ¬G i a → lost a)
    (hcheck : ∀ i a, 0 < μ.p a → S.active i a →
      9 / 10 * d i ≤ prob (kernel μ (S.view i) a) (D i) ∧
      prob (kernel μ (S.view i) a) (fun b => D i b ∧ G i b) ≤ d i / 2) :
    S.count μ ≤ 5 * C * prob μ.p lost := by
  have h₁ : v / 5 * S.count μ ≤ S.risk μ (fun i a => D i a ∧ ¬G i a) := by
    apply S.lower μ
    intro i a ha hs
    obtain ⟨hl, hu⟩ := hcheck i a ha hs
    have he : prob (kernel μ (S.view i) a) (D i) =
        prob (kernel μ (S.view i) a) (fun b => D i b ∧ G i b) +
        prob (kernel μ (S.view i) a) (fun b => D i b ∧ ¬G i b) := by
      unfold prob
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      by_cases hg : G i b <;> simp [flag, hg]
    linarith [hd i]
  have h₂ := S.removed_risk μ D G lost hborn hgone
  apply le_of_mul_le_mul_left _ hv
  linarith

/-- Match each retirement to its own preceding insertion. The new
retained event is contained in the old one for that edge. This is the
optional stopping argument on the two actual transcript partitions. -/
theorem retirement {T' : Type*} (R : Selections Ω ι T') (early late : ι → Ω → Prop)
    {u : ℝ} (hu : 0 < u)
    (hpair : ∀ i a, R.active i a → late i a → S.active i a ∧ early i a)
    (hadd : ∀ i a, 0 < μ.p a → S.active i a →
      prob (kernel μ (S.view i) a) (early i) ≤ u)
    (hret : ∀ i a, 0 < μ.p a → R.active i a →
      4 * u ≤ prob (kernel μ (R.view i) a) (late i)) :
    4 * R.count μ ≤ S.count μ := by
  have h₁ := S.upper μ early hadd
  have h₂ := R.lower μ late hret
  have h₃ : R.risk μ late ≤ S.risk μ early := sum_le_sum fun i _ =>
    prob_mono μ.nonneg fun a h => hpair i a h.1 h.2
  apply le_of_mul_le_mul_left _ hu
  linarith

/-- Other retirements use distinct new endpoints of the growing cover.
Unretired edges also use distinct cover vertices. -/
theorem insertions {T' : Type*} (R : Selections Ω ι T') (A : Ω → ℝ)
    (hret : 4 * R.count μ ≤ S.count μ)
    (hpath : ∀ a, 0 < μ.p a → S.tally a ≤ R.tally a + 2 * A a) :
    S.count μ ≤ 3 * avg μ A := by
  have he := avg_mono μ hpath
  rw [avg_add, avg_scale] at he
  have hn := S.count_nonneg μ
  unfold count at hret hn ⊢
  linarith

end Selections
end
end SFM.Epoch
