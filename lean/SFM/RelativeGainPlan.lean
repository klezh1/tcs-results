module
public import SFM.RelativeGainReport
public import SFM.RelativeGainLaunch
public import SFM.InformationCostPlan

/-!
# Prospective menu experiments with varying lengths

A report may omit paid sign observations and intermediate ratio bits.
Its gain is bounded by the gain of the plan that observes the whole
word. Different settings are allowed different observation lengths.
-/

@[expose] public section
namespace SFM
open Finset Resample Movement InformationCost Prior RelativeGain LiveProgress
open scoped Classical
noncomputable section

namespace InformationCost.Plan

variable {Ω Code Q A R Y ι B σ τ D : Type} {S : List Q → Type}
    [Fintype B] [Fintype R] (P : Kernels.Problem Ω Code Q A R Y S)
    (x : ι → Ω) (p : Plan ι Q R Y B σ τ S) (paid : List Q)

def wordLaw (i : ι) : Law (Word R B p.length) where
  p w := p.pilot.likelihood P x p.localState paid i (List.ofFn w)
  nonneg _ := p.pilot.likelihood_nonneg _ _ _ _ _ _
  total := p.pilot.likelihood_total _ _ _ _ _ _

variable [Fintype ι] (μ : Law ι) {L U : Type*} {Z : U → Type*}
    [Fintype L] [Fintype U] [∀ j, Fintype (Z j)]
    (X : L → ι → Bool) (W : Records ι U Z)

theorem word_trial :
    combine μ (p.wordLaw P x paid) = trialLaw P x p.pilot p.localState paid μ p.length := rfl

theorem report_le [Fintype D] (report : Word R B p.length → D)
    {b n : ℝ} (hb : 0 < b) (hn : 0 < n) :
    decrease (reported μ (p.wordLaw P x paid) report) Prod.snd
      (bits Prod.fst X) (pull Prod.fst W) b n ≤
      p.gain P x paid μ X W b n :=
  report_decrease μ (p.wordLaw P x paid) report X W hb hn

variable {E : Type*} (f : E → Plan ι Q R Y B σ τ S) (cost : E → ℕ)

theorem report_tested [Fintype D] (e : E) (report : Word R B (f e).length → D)
    {b n a : ℝ} (hb : 0 < b) (hn : 0 < n) (ha : (cost e : ℝ) ≤ a) :
    (tests P x f cost paid μ X W b n).tested a
      (decrease (reported μ ((f e).wordLaw P x paid) report)
        Prod.snd (bits Prod.fst X) (pull Prod.fst W) b n) :=
  Tests.tested_single (T := tests P x f cost paid μ X W b n) e ha
    ((f e).report_le P x paid μ X W report hb hn)

end InformationCost.Plan

end
end SFM
