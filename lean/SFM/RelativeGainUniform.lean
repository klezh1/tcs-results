module
public import SFM.RelativeGainExplicit
public import SFM.RelativeGainStock
public import SFM.RelativeGainCellCost

/-!
# The fixed window menu implements every supported probe

No choices of tapes, geometry, prior or paid history enter the definition
of the menu. Four paid addresses per possible window expose the required
initial ratios. The bisection queries pay for all further observations.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame.Windows.ProbeLayout
open Finset Interleave SampleGrid PressureAssembly Slab RelativeGain MeasuredSample
open PriceTransport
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
open Kernels

variable {paid : History α} {n : ℕ} (M : FiniteMenu.Global n)

/-- The allowed activation vector is constrained only coordinate by
coordinate. In particular, no list of joint signal distributions is needed. -/
theorem from_supported (hW : Fintype.card W ≤ M.bound)
    (hd : ∀ k, ∃ a ∈ M.numbers, B.prob k = (a : ℝ))
    (hp : ∀ z u k, (rectangle (B.pre k) (cover D.A (L.atoms z k))
      (cover D.A (R.atoms u k))).Supported paid) (z : L.Draw) (u : R.Draw) :
    Implements paid (calls ι) (bits ι W) (discrete α (Pick L R)) (C.experiment z u)
      (FiniteMenu.totals (FiniteMenu.step (rectForms α) M.numbers) M.bound) := by
  choose a ha he using hd
  let r := fun k => rectangle (B.pre k) (cover D.A (L.atoms z k)) (cover D.A (R.atoms u k))
  let w := fun k => (r k).combine (r k) (a k) 0
  have hr : ∀ k, r k ∈ rectForms α := fun k => rect_mem (Subset.refl _) _ _ _
  have hw : ∀ k, w k ∈ FiniteMenu.step (rectForms α) M.numbers :=
    fun k => FiniteMenu.mem_step (hr k) (hr k) (ha k) M.zero
  have hs : ∀ k, (r k).Supported paid := hp z u
  refine C.provided ((FiniteMenu.step_subset _ _).trans (FiniteMenu.subset_totals _ _)) z u paid w
    (FiniteMenu.masses_subset hw hW) (fun k => Form.combine_supported (hs k) (hs k) _ _) ?_
  intro k f
  simp [w, r, Form.eval_combine, eval_rectangle, share, he k]

/-- The allowed activation vector is constrained only coordinate by
coordinate. In particular, no list of joint signal distributions is needed. -/
theorem uniform (hW : Fintype.card W ≤ M.bound)
    (hd : ∀ k, ∃ a ∈ M.numbers, B.prob k = (a : ℝ))
    (hp : ∀ z u k, HasCorners paid (B.pre k) (cover D.A (L.atoms z k))
      (cover D.A (R.atoms u k))) (z : L.Draw) (u : R.Draw) :
    Implements paid (calls ι) (bits ι W) (discrete α (Pick L R)) (C.experiment z u)
      (FiniteMenu.totals (FiniteMenu.step (rectForms α) M.numbers) M.bound) := by
  apply C.from_supported M hW hd _ z u
  intro l r k
  obtain ⟨hb,h₁,h₂,ht⟩ := hp l r k
  exact (Paid.mk hb h₁ h₂ ht).supported

/-- An elementary length cap for use in the controller's arithmetic. -/
theorem steps (ι W : Type) [Fintype ι] [Fintype W] {n : ℕ} (hn : Fintype.card ι ≤ n)
    (hW : Fintype.card W ≤ n) : calls ι + bits ι W + 1 ≤ 11 * n + 5 := by
  have h := Nat.clog_le_of_le_pow (hn.trans (Nat.lt_two_pow_self (n := n)).le)
  unfold calls bits
  omega

end
end SFM.LiveProgress.Frame.Windows.ProbeLayout
