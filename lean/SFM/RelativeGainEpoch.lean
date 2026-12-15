module
public import SFM.RestrictionAuditLaunch
public import SFM.RelativeGainUniform

/-!
# Physical epoch launch with the global menu

Given four measured corner addresses for each permissible tape and
window, the live receipt can be instantiated in the prior-independent
physical menu. The theorem has no hypotheses about existence of a
policy, payment of future samples or realization of any report law.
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
    (M : FiniteMenu.Global n) {paid : List (Finset (Fin n))}

variable {D : Layout (Fin E.restriction.size) ι σ} {r : (Fin E.restriction.size) ↪ β} {t : Slab.Scale ι}
    (H : Site.Reached (supported μ E.keep (E.retained_pos μ s ha)) (fun a => (v a).val) M.target paid E.restriction D)
    (V : H.site.Measurements r t)
    {B : V.frame.Windows W} {h : V.frame.Positive}
    {J : I → Type} {S : ∀ i, V.frame.Setting (J i)}
    {L : Side (Fin E.restriction.size) ι W γ} {R : Side (Fin E.restriction.size) ι W δ} {N : ℕ} {q : ℝ}
    (C : B.ProbeLayout h S L R N q)
variable {Draw Data : Type} [Fintype Draw]
    {T time : ℕ} (wt : ℕ → Ω → ℝ) (erase : ℕ → Ω → Prop)
    (next : L.Draw × R.Draw → Physical.Continue Ω (Finset (Fin n)) (Kernels.Menu.Signs M.I)
      Draw (Pick L R) Data (M.observation).Label)


theorem launch_supported (hn : s.n = n) (ht : time ≤ T)
    (hw : ∀ a, μ.p a = wt time a / ∑ c, wt time c) (hw₀ : ∀ a, 0 ≤ wt time a)
    (hb : ∃ b, ∀ a, 0 < μ.p a → (E.keep a ↔ ∀ j, b ≤ j → j ≤ time → ¬ erase j a))
    (hs : E.Stable (fun a => designated (v a).val) μ s)
    (hp : ∀ U ∈ complete D E.restriction.labels, U ∈ paid)
    (hW : Fintype.card W ≤ M.bound)
    (hd : ∀ k, ∃ a ∈ M.numbers, B.prob k = (a : ℝ))
    (hc : ∀ z u k, (rectangle (B.pre k) (Interleave.cover D.A (L.atoms z k))
      (Interleave.cover D.A (R.atoms u k))).Supported (available E.restriction.labels paid)) :
    let P := M.observation.exactProblem IsSubmodular
    let X := RestrictionAudit.bits (fun a => designated (v a).val)
    ∃ p : L.Draw × R.Draw → Tree M.observation (Pick L R) paid (calls ι)
        (LiveProgress.Frame.Windows.ProbeLayout.bits ι W),
      C.recording.Launch s (Plan.tests P v
        (fun z => Physical.stage P v (p z) (wt time) H.site.incumbent (next z))
        (fun _ => calls ι) paid μ X (rowRecords X wt erase s n T time)
        (s.p (-960000)) s.n) := by
  have hq : (calls ι : ℝ) ≤ allowance s := by
    apply within s D
    rw [hn, Fintype.card_fin]
    exact_mod_cast E.restriction.size_le
  have hep := M.window_project E.restriction.size_le (expand E.restriction.labels)
    (some (expand E.restriction.labels ∅))
  have hmeas := C.from_supported M hW hd hc
  exact E.launch ha v H V C hmeas hep wt erase next hn ht hw hw₀ hb hs hp hq

theorem launch_windows (hn : s.n = n) (ht : time ≤ T)
    (hw : ∀ a, μ.p a = wt time a / ∑ c, wt time c) (hw₀ : ∀ a, 0 ≤ wt time a)
    (hb : ∃ b, ∀ a, 0 < μ.p a → (E.keep a ↔ ∀ j, b ≤ j → j ≤ time → ¬ erase j a))
    (hs : E.Stable (fun a => designated (v a).val) μ s)
    (hp : ∀ U ∈ complete D E.restriction.labels, U ∈ paid)
    (hW : Fintype.card W ≤ M.bound)
    (hd : ∀ k, ∃ a ∈ M.numbers, B.prob k = (a : ℝ))
    (hc : ∀ z u k, Repair.four (expand E.restriction.labels)
      (B.pre k ∪ Interleave.cover D.A (L.atoms z k))
      (B.pre k ∪ Interleave.cover D.A (R.atoms u k)) ⊆ paid.toFinset) :
    let P := M.observation.exactProblem IsSubmodular
    let X := RestrictionAudit.bits (fun a => designated (v a).val)
    ∃ p : L.Draw × R.Draw → Tree M.observation (Pick L R) paid (calls ι)
        (LiveProgress.Frame.Windows.ProbeLayout.bits ι W),
      C.recording.Launch s (Plan.tests P v
        (fun z => Physical.stage P v (p z) (wt time) H.site.incumbent (next z))
        (fun _ => calls ι) paid μ X (rowRecords X wt erase s n T time)
        (s.p (-960000)) s.n) := by
  apply E.launch_supported ha v M H V C wt erase next hn ht hw hw₀ hb hs hp hW hd
  intro z u k
  obtain ⟨hb,h₁,h₂,ht⟩ := corners_of_four _ _ ((C.left u).separate k z) (hc z u k)
  exact (Paid.mk hb h₁ h₂ ht).supported

end
end SFM.RestrictionAudit.Epoch
