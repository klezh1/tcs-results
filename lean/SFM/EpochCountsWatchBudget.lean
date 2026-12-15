module

public import SFM.EpochCountsResets

/-!
# Allowing a posted reset on the first marking of each epoch

Feedback leaves room to count such a reset even if no support, mark or
retained probability has changed. This makes the initial installation
rule independent of what happens later in the epoch.
-/

@[expose] public section
namespace SFM.EpochCounts.Marks
open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L R E J I Z W : Type*}
  [Fintype Ω] [Fintype R] [Fintype L] [Fintype E] [Fintype J] [Fintype I] [Fintype W]
  {H : History Ω T} {N n C : ℕ} {s : Scale} {X : L → Ω → Bool} {r : R → ℝ}
  {M : Levels s H X E N n r}

theorem plus_starts {loss : E → Ω → Prop} (A : Marks M loss J I Z)
    (hs : Sizes s n L R) (hJ : (Fintype.card J : ℝ) ≤ s.p 1000)
    (hc : A.Covered) (start : E → Ω → Prop)
    (cycle : Feedback s (∑ e, prob H.μ.p (start e)) (removed H.μ loss))
    (Tg : W → Ω → Prop)
    (triggers : removed H.μ loss ≤ s.p 544000 →
      (∑ w, prob H.μ.p (Tg w)) ≤ s.p 34592005)
    (reset : Ω → ℝ)
    (hpath : ∀ a, 0 < H.μ.p a → reset a ≤
      events start a + ((A.labels a).card + Levels.high M a + events Tg a)) :
    avg H.μ reset ≤ s.p 34624000 := by
  obtain ⟨hr,h₀⟩ := feedback_bounds cycle
  have ht := triggers (hr.trans (s.mono (by decide)))
  have h₁ := A.expected hs hJ hc
  have h₂ := high_expected (M := M) hs
  have h₃ : s.p 32963000 * removed H.μ loss ≤ s.p 33507000 := s.combine hr (by decide)
  have h := avg_mono H.μ hpath
  simp only [avg_add,mean_events] at h
  linarith only [h, ht, h₀, h₁, h₂, h₃, s.nn 34592005,
    s.mono (show (32000026:ℤ) ≤ 34592005 by decide),
    s.mono (show (33507000:ℤ) ≤ 34592005 by decide),
    s.mono (show (33920100:ℤ) ≤ 34592005 by decide),
    s.mono (show (33920009:ℤ) ≤ 34592005 by decide),
    s.step_le (show (34592005:ℤ) < 34624000 by decide)]

end
end SFM.EpochCounts.Marks
