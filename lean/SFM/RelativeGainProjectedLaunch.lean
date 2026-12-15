module
public import SFM.RelativeGainOffer
public import SFM.RelativeGainProjectPolicy

/-!
# A menu of physically realized permutation tests

The required physical signs are the projections of one finite stock of
virtual forms. The address map can merge addresses. The table is only
required to be the intended minor on the retained positive rows. Every
tape pair is a separate universal-word plan. Thus the full outcome word,
and the controller's ordinary gain for that word, include all intermediate
signals of both the window lottery and the sampled cell.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame.Windows.ProbeLayout
open Finset PressureAssembly Slab RelativeGain MeasuredSample
open FiniteMenu InformationCost Movement InternalPrice.Rates
open scoped Classical
noncomputable section

variable {α ι σ β Ω I W γ δ : Type}
    [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
    [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
    {A : Frame D r t Ω} {B : A.Windows W} {h : A.Positive}
    [Fintype W] [DecidableEq W] {J : I → Type} {S : ∀ i, A.Setting (J i)}
    {L : Side α ι W γ} {R : Side α ι W δ}
    {N : ℕ} {g : ℝ}
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (C : B.ProbeLayout h S L R N g)
    {Q : Type} [Fintype Q]
    {localPaid : History α} {paid : List Q} {F : Forms α} {b : ℕ}
    {G : Finset (Kernels.Form Q)} {φ : Finset α → Q} {o : Option Q}
    (hf : ∀ z u, Implements localPaid (calls ι) b (discrete α (Pick L R)) (C.experiment z u) F)
    (e : Projected (FiniteMenu.menu F) φ o G)
    (hk : ∀ a ∈ localPaid, φ a ∈ paid) (ho : (offset o).Supported paid)
    (legal : (Q → ℝ) → Prop) (x : Ω → {f // legal f})
    (reply : Kernels.Menu.Signs ↥G)
    [Fintype Ω] {μ : Resample.Law Ω}
    (hr : ∀ i, i ∈ A.ν.support → 0 < μ.p i → observe G (x i).val paid = reply)
    (hx : ∀ i, i ∈ A.ν.support → 0 < μ.p i → localTable φ o (x i).val = (A.V i).f)

include hf e hk ho hr hx

theorem policies :
    ∃ policy : L.Draw × R.Draw → Tree (FiniteMenu.menu G) (Pick L R) paid (calls ι) b,
    ∀ z (i : ↥A.ν.support), 0 < μ.p i.val → ∀ f : Pick L R → ℝ,
      (PolicyTrace.trial (MeasuredSample.experiment (FiniteMenu.menu G) legal (fun _ _ => True))
        (x i) (policy z)).mean (fun j => f j.answer) =
      ∑ a, C.recording.chance z.1 z.2 i a * f a := by
  let kept i := i ∈ A.ν.support ∧ 0 < μ.p i
  have hs : ∀ i, kept i → IsSubmodular (localTable φ o (x i).val) := by
    intro i hi
    rw [hx i hi.1 hi.2]
    exact (A.V i).submodular
  choose policy hp using fun z : L.Draw × R.Draw =>
    Physical.discrete_project e hk ho legal x kept reply (fun i q => hr i q.1 q.2) hs
      (hf z.1 z.2)
  refine ⟨policy, fun z i hi f => ?_⟩
  rw [hp z i ⟨i.property, hi⟩ f, hx _ i.property hi, C.payoff]

variable {Draw Data M : Type} [Fintype Draw] [Fintype M]
    {n horizon time : ℕ} {s : Budget.Scale}
    {keep : Ω → Prop} {X : M → Ω → Bool} {label : α → M}
    {wt : ℕ → Ω → ℝ} {erase : ℕ → Ω → Prop}
    (H : Rows.Check s n horizon time μ X wt erase keep label)
    (hν : A.ν = PriceTransport.Channel.restrict μ keep
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) H.half))
    (hX : ∀ i a, a ∈ A.ν.support →
      Posterior.bit (A.V a).X i = flag (fun c => X (label i) c = true) a)
    (hw : ∀ i, 0 ≤ wt time i)
    (hq : (calls ι : ℝ) ≤ allowance s)
    (y : Q)
    (next : L.Draw × R.Draw → Physical.Continue Ω Q (Kernels.Menu.Signs ↥G)
      Draw (Pick L R) Data (FiniteMenu.menu G).Label)

include H hν hX hw hq in
theorem launch_projected :
    let K := (FiniteMenu.menu G).exactProblem legal
    ∃ policy : L.Draw × R.Draw → Tree (FiniteMenu.menu G) (Pick L R) paid (calls ι) b,
      C.recording.Launch s (Plan.tests K x
        (fun z => Physical.stage K x (policy z) (wt time) y (next z))
        (fun _ => calls ι) paid μ X (rowRecords X wt erase s n horizon time)
        (s.p (-960000)) s.n) := by
  obtain ⟨p,hp⟩ := C.policies hf e hk ho legal x reply hr hx
  exact ⟨p, C.recording.launch_physical H hν hX _ x paid p y next
    (Classical.choice C.exists_pick) hw hq hp⟩

end
end SFM.LiveProgress.Frame.Windows.ProbeLayout
