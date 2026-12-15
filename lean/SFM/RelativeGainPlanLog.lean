module
public import SFM.RelativeGainNode
public import SFM.FiniteMenuBind
public import SFM.FilterChoice

/-!
# Deterministic sign observations are covered by the candidate menu

The physical transcript determines the deterministic log on every
positive outcome. Agreement on zero-probability outcomes is unnecessary.
-/

@[expose] public section
namespace SFM
open Finset Resample Movement InformationCost Prior RelativeGain
open scoped Classical
noncomputable section

namespace InformationCost.Plan

variable {Ω Code Q A R Y ι B σ τ D : Type} {S : List Q → Type}
    [Fintype B] [Fintype R] (P : Kernels.Problem Ω Code Q A R Y S)
    (x : ι → Ω) (p : Plan ι Q R Y B σ τ S) (paid : List Q)
    [Fintype ι] (μ : Law ι) {L U : Type*} {Z : U → Type*}
    [Fintype L] [Fintype U] [∀ j, Fintype (Z j)]
    (X : L → ι → Bool) (W : Records ι U Z)

theorem deterministic_report (f : ι → D) (g : Word R B p.length → D)
    (hc : ∀ i, 0 < μ.p i → ∀ r : D → ℝ, avg (p.wordLaw P x paid i) (fun a => r (g a)) = r (f i))
    {b n : ℝ} (hb : 0 < b) (hn : 0 < n) :
    decrease μ f X W b n ≤ p.gain P x paid μ X W b n := by
  let ν := trialLaw P x p.pilot p.localState paid μ p.length
  let h := fun a : Point ι R B p.length => g a.2
  have hp : Projects μ ν Prod.fst := trial_rows _ _ _ _ _ _ _
  have hf (a : Point ι R B p.length) (ha : 0 < ν.p a) : h a = f a.1 := by
    let rowLaw := p.wordLaw P x paid a.1
    have ht : 0 < rowLaw.p a.2 := pos_of_mul_pos_right ha (μ.nonneg _)
    by_contra he
    let v := fun z => if z = f a.1 then (0:ℝ) else 1
    have hs : 0 < avg rowLaw (fun w => v (g w)) := by
      apply sum_pos'
      · exact fun w _ => mul_nonneg (rowLaw.nonneg _) (by simp only [v]; split <;> simp)
      · refine ⟨a.2,mem_univ _,mul_pos ht ?_⟩
        simp [v, show g a.2 ≠ f a.1 from he]
    rw [hc a.1 (hp.positive ha) v] at hs
    simp [v] at hs
  rw [← hp.decrease_eq X W b n f h (fun a c ha hc => by rw [hf a ha,hf c hc])]
  exact decrease_le ν h Prod.snd (fun _ _ he => congrArg g he) _ _ hb hn

end InformationCost.Plan

namespace RelativeGain.Physical
open FiniteMenu PolicyTrace

variable {Q Y ι B σ : Type} [Fintype Q] [Fintype ι] [Fintype B]
    {F : Finset (Kernels.Form Q)} (legal : (Q → ℝ) → Prop)
    (x : ι → {f // legal f}) {h : List Q} {q : ℕ}
    (t : Transfer.Plan Q (Kernels.Menu.Signs ↥F) Y q)
    (w : ι → ℝ) (y : Q) (next : Continue ι Q (Kernels.Menu.Signs ↥F) B Y σ (menu F).Label)
    (hw : ∀ i, 0 ≤ w i) (μ : Law ι) (hpos : ∀ i, 0 < μ.p i → 0 < w i)
    {L U : Type*} {Z : U → Type*} [Fintype L] [Fintype U] [∀ j, Fintype (Z j)]
    (X : L → ι → Bool) (W : Records ι U Z)

include hw hpos in
theorem log_gain {b n : ℝ} (hb : 0 < b) (hn : 0 < n) :
    decrease μ (fun i => planLog (x i).val h t) X W b n ≤
      (stage ((menu F).exactProblem legal) x (asPolicy h t) w y next).gain
        ((menu F).exactProblem legal) x h μ X W b n := by
  let P := (menu F).exactProblem legal
  let v : (Q → ℝ) → Y → Prop := fun _ _ => True
  apply Plan.deterministic_report _ _ _ _ _ _ _ _
    (report (B := B) P x (asPolicy h t) w y [] Trace.log) _ hb hn
  intro i hi r
  exact (stage_payoff P x (asPolicy h t) w y next hw v (hpos i hi) [] Trace.log r).trans
    (trial_asPolicy legal v (x i) h t (fun z => r z.log))

end RelativeGain.Physical
end
end SFM
