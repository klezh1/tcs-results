module

public import SFM.RestrictionAuditSite
public import SFM.RestrictionAuditCorners
public import SFM.RelativeGainProjectedLaunch

/-!
# Launching a measured cell experiment from a physical epoch

The sole law used to price the experiment is the ordinary posterior.
The restricted table and the sampled-cell identity are needed only on
its positive retained support. The program itself is defined even on
a world excluded by an earlier filter.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Epoch

open Finset Slab LiveProgress PressureAssembly RelativeGain MeasuredSample
open LiveProgress.Frame.Windows.ProbeLayout InformationCost InternalPrice.Rates
open scoped Classical
noncomputable section

variable {n : ℕ} {Ω β σ ι W I γ δ : Type} [Fintype Ω] [Fintype σ] [Fintype ι]
    [Fintype W] [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]
    [DecidableEq W] [DecidableEq ι] [LinearOrder β]
    {g : Ground n} (E : Epoch g Ω) {μ : Resample.Law Ω} {s : Budget.Scale}
    (ha : E.admitted μ s)
    (v : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f})
    {K : Finset (Kernels.Form (Finset (Fin n)))} {paid : List (Finset (Fin n))}

variable {D : Layout (Fin E.restriction.size) ι σ} {r : (Fin E.restriction.size) ↪ β} {t : Slab.Scale ι}
    (H : Site.Reached (supported μ E.keep (E.retained_pos μ s ha)) (fun a => (v a).val) K paid E.restriction D)
    (V : H.site.Measurements r t)
    {B : V.frame.Windows W} {h : V.frame.Positive}
    {J : I → Type} {S : ∀ i, V.frame.Setting (J i)}
    {L : Side (Fin E.restriction.size) ι W γ} {R : Side (Fin E.restriction.size) ι W δ} {N : ℕ} {q : ℝ}
    (C : B.ProbeLayout h S L R N q)
    {F : Forms (Fin E.restriction.size)} {b : ℕ}
    (hf : ∀ z u, Implements (available E.restriction.labels paid)
      (calls ι) b (discrete (Fin E.restriction.size) (Pick L R)) (C.experiment z u) F)
    (e : FiniteMenu.Projected (FiniteMenu.menu F) (expand E.restriction.labels)
      (some (expand E.restriction.labels ∅)) K)

variable {Draw Data : Type} [Fintype Draw]
    {T time : ℕ} (wt : ℕ → Ω → ℝ) (erase : ℕ → Ω → Prop)
    (next : L.Draw × R.Draw → Physical.Continue Ω (Finset (Fin n)) (Kernels.Menu.Signs ↥K)
      Draw (Pick L R) Data (FiniteMenu.menu K).Label)

include hf e in
theorem launch (hn : s.n = n) (ht : time ≤ T)
    (hw : ∀ a, μ.p a = wt time a / ∑ c, wt time c) (hw₀ : ∀ a, 0 ≤ wt time a)
    (hb : ∃ b, ∀ a, 0 < μ.p a → (E.keep a ↔ ∀ j, b ≤ j → j ≤ time → ¬ erase j a))
    (hs : E.Stable (fun a => designated (v a).val) μ s)
    (hp : ∀ U ∈ complete D E.restriction.labels, U ∈ paid)
    (hq : (calls ι : ℝ) ≤ allowance s) :
    let P := (FiniteMenu.menu K).exactProblem IsSubmodular
    let X := RestrictionAudit.bits (fun a => designated (v a).val)
    ∃ p : L.Draw × R.Draw → Tree (FiniteMenu.menu K) (Pick L R) paid (calls ι) b,
      C.recording.Launch s (Plan.tests P v
        (fun z => Physical.stage P v (p z) (wt time) H.site.incumbent (next z))
        (fun _ => calls ι) paid μ X (rowRecords X wt erase s n T time)
        (s.p (-960000)) s.n) := by
  have hc := E.rows μ _ hn ht wt erase hw hb ha hs
  exact C.launch_projected hf e (available_paid _ _) (offset_known D _ hp) IsSubmodular v
    H.reply.signs (fun i hi _ => (H.reply.same i hi).symm)
    (fun i hi _ => (V.table i hi).symm) hc rfl (E.launch_bit H V) hw₀ hq H.site.incumbent next

end
end SFM.RestrictionAudit.Epoch
