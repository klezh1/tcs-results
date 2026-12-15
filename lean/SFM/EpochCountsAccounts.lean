module
public import SFM.EpochCountsMarks
public import SFM.InformationCostHistory

/-!
# Epoch start and reset estimates for the stopped experiment

First charge starts, without an a priori bound on the rejected mass.
Only the second estimate uses the resulting feedback bound. All counts
are evaluated under the same ordinary law, including failed checks and
the final overshooting batch.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L R E J I Z W : Type*}
  [Fintype Ω] [Fintype R] [Fintype L] [Fintype E] [Fintype J] [Fintype I]
  {H : History Ω T} {N n C : ℕ} {s : Scale} {X : L → Ω → Bool} {r : R → ℝ}
  {loss : E → Ω → Prop} {M : Levels s H X E N n r}

/-- Count triggered events, also on paths that later fail. -/
def events {ι : Type*} [Fintype ι] (P : ι → Ω → Prop) (a : Ω) := ∑ i, flag (P i) a

theorem mean_events {ι : Type*} [Fintype ι] (μ : Law Ω) (P : ι → Ω → Prop) :
    avg μ (events P) = ∑ i, prob μ.p (P i) := by
  unfold events
  rw [avg_sum]
  rfl

/-- A proposed cap on the rejection probability can be applied directly
to the terminal posterior on each public expiration event. -/
theorem cap_charge (μ : Law Ω) (endView : E → Ω → Z)
    (cap : E → Ω → Prop) (loss : E → Ω → Prop)
    (known : ∀ e a b, endView e a = endView e b → (cap e a ↔ cap e b))
    (trigger : ∀ e a, 0 < μ.p a → cap e a →
      s.p (-31360000) ≤ prob (kernel μ (endView e) a) (loss e)) :
    (∑ e, prob μ.p (cap e)) ≤ s.p 31360000 * removed μ loss := by
  let S : Epoch.Selections Ω E Z := ⟨endView, cap, known⟩
  have hk := S.lower μ loss trigger
  have hm : S.risk μ loss ≤ removed μ loss :=
    sum_le_sum fun _ _ => prob_mono μ.nonneg fun _ h => h.2
  rw [S.count_eq] at hk
  apply le_of_mul_le_mul_left _ (s.positive (-31360000))
  rw [← mul_assoc, s.mul, show (-31360000:ℤ) + 31360000 = 0 by decide, s.pzero, one_mul]
  exact hk.trans hm

namespace Marks
variable (A : Marks M loss J I Z)

omit [Fintype E] [Fintype J] [Fintype I] in
/-- Exits caused by hitting the support cap. -/
theorem support_charge (hs : Sizes s n L R) :
    avg H.μ (Levels.expirations M) ≤ s.p 1 / 4 * s.p 32000024 :=
  (Levels.expiration_bound M hs.hn hs.labels hs.actual).trans
    (mul_le_mul_of_nonneg_right hs.product (s.nn _))

private theorem sum_start (s : Scale) {B : ℝ} (hB : 0 ≤ B) :
    1 + s.n + s.p 32000016 + s.p 1 / 4 * s.p 32000024 +
        (s.p 31680100 + s.p 30723000 * B) + s.p 31360000 * B ≤
      s.p 1 * (s.p 32000024 + s.p 31360000 * B) := by
  have h₁ : 1 ≤ s.p 32000024 := s.one_le.trans (s.unit.symm.le.trans (s.mono (by decide)))
  have h₂ : s.n ≤ s.p 32000024 := s.unit.symm.le.trans (s.mono (by decide))
  have h₃ := s.mono (show (32000016:ℤ) ≤ 32000024 by decide)
  have h₄ := s.mono (show (31680100:ℤ) ≤ 32000024 by decide)
  have h₅ := mul_le_mul_of_nonneg_right (s.mono (show (30723000:ℤ) ≤ 31360000 by decide)) hB
  have h₆ : 32 ≤ s.p 1 := by simpa [Budget.Scale.p] using s.step
  have h₇ := mul_le_mul_of_nonneg_right h₆ (s.nn 32000024)
  have h₈ := mul_le_mul_of_nonneg_right h₆ (mul_nonneg (s.nn 31360000) hB)
  linarith only [h₁, h₂, h₃, h₄, h₅, h₇, h₈, mul_nonneg (s.nn 31360000) hB]

/-- A later epoch starts only after an ordinary identification, a
relative expiration, an oversize support, an oversize mark set or a
rejection cap. There are at most n ordinary identifications. -/
theorem starts (hs : Sizes s n L R) (hJ : (Fintype.card J : ℝ) ≤ s.p 1000)
    (hc : A.Covered) (F : InformationCost.Bounds s L n C (InformationCost.horizon L N))
    (u v : E → Stop H) (hv : InformationCost.Intervals N u v)
    (rel cap start : E → Ω → Prop)
    (hrel : ∀ e a, 0 < H.μ.p a → rel e a → InformationCost.Moved s X (u e) (v e) a)
    (hcap : (∑ e, prob H.μ.p (cap e)) ≤ s.p 31360000 * removed H.μ loss)
    (hpath : ∀ a, 0 < H.μ.p a →
      events start a ≤ 1 + s.n + events rel a + Levels.expirations M a +
        A.expirations a + events cap a) :
    (∑ e, prob H.μ.p (start e)) ≤
      s.p 1 * (s.p 32000024 + s.p 31360000 * removed H.μ loss) := by
  have he := avg_mono H.μ hpath
  simp only [avg_add, avg_const, mean_events] at he
  have h₁ := InformationCost.expirations_from_history X s n N F u v hv rel hrel
  have h₂ := support_charge (M := M) hs
  have h₃ := A.expiration_bound hs hJ hc
  exact he.trans ((add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl h₁) h₂) h₃) hcap).trans (sum_start s (removed_nn H.μ loss)))

/-- The trigger estimate only needs to be invoked after feedback. -/
theorem resets [Fintype W] (hs : Sizes s n L R) (hJ : (Fintype.card J : ℝ) ≤ s.p 1000)
    (hc : A.Covered) (start : E → Ω → Prop)
    (cycle : Feedback s (∑ e, prob H.μ.p (start e)) (removed H.μ loss))
    (Tg : W → Ω → Prop)
    (triggers : removed H.μ loss ≤ s.p 544000 →
      (∑ w, prob H.μ.p (Tg w)) ≤ s.p 34592005)
    (reset : Ω → ℝ)
    (hpath : ∀ a, 0 < H.μ.p a → reset a ≤
      (A.labels a).card + Levels.high M a + events Tg a) :
    avg H.μ reset ≤ s.p 34624000 := by
  have hr := (feedback_bounds cycle).1
  have ht := triggers (hr.trans (s.mono (by decide)))
  have h₁ := A.expected hs hJ hc
  have h₂ := high_expected (M := M) hs
  have h₃ : s.p 32963000 * removed H.μ loss ≤ s.p 33507000 := s.combine hr (by decide)
  have h := avg_mono H.μ hpath
  rw [avg_add, avg_add, mean_events] at h
  linarith only [h, ht, h₁, h₂, h₃, s.nn 34592005,
    s.mono (show (33507000:ℤ) ≤ 34592005 by decide),
    s.mono (show (33920100:ℤ) ≤ 34592005 by decide),
    s.mono (show (33920009:ℤ) ≤ 34592005 by decide),
    s.step_le (show (34592005:ℤ) < 34624000 by decide)]

end Marks

/-- Membership costs include a factor for the number of padded
partitions and binary counter levels. No reset or rejection bound enters
the installation estimate. -/
theorem installations (M : Levels s H X E N n r) (hs : Sizes s n L R)
    (installed : Ω → ℝ)
    (hpath : ∀ a, 0 < H.μ.p a → installed a ≤
      s.p 1000 * ∑ j, Levels.size M j a) :
    avg H.μ installed ≤ s.p 63776000 := by
  have h := avg_mono H.μ hpath
  rw [avg_scale] at h
  refine h.trans (s.combine ?_ (show (1000:ℤ) + 63745001 ≤ 63776000 by decide))
  exact (Levels.memberships M hs.hn hs.labels hs.actual hs.factor).trans
    ((mul_le_mul_of_nonneg_right hs.levels (s.nn _)).trans_eq (s.mul _ _))

end
end SFM.EpochCounts
