module
public import SFM.RelativeGainCellLaw
public import SFM.MeasuredSampleBuildsGrid

/-!
# A finite sign menu for all tape choices

The committed sampler first chooses a window using its recorded
rectangle mass and rational activation weight. It then runs a grid
experiment with at most 8⌈log₂ m⌉ + 4 new queries on m atom names.
All tape pairs work in one joint menu, fixed before any replies.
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

def calls (ι : Type) [Fintype ι] : ℕ := 8 * Nat.clog 2 (Fintype.card ι) + 4

theorem draw_compiles (z : L.Draw) (u : R.Draw) (k : W) (paid : History α) :
    Compiles paid (calls ι) (discrete α (Pick L R)) (C.draw z u k) := by
  have h₁ := Nat.clog_mono_right 2 (List.Nodup.length_le_card (C.distinctL z k))
  have h₂ := Nat.clog_mono_right 2 (List.Nodup.length_le_card (C.distinctR u k))
  have hd : 4 * SampleGrid.depth (L.atoms z k) (R.atoms u k) + 4 + 0 ≤ calls ι := by
    unfold SampleGrid.depth calls
    omega
  let a : Option (ι × ι) → Goal α (Pick L R) := fun x _ f => f (C.answer z u k x)
  have hs := Builds.grid (h := paid) D.A (B.pre k) ((C.left u).separate k z)
  exact (hs.continue_fixed (D := discrete α (Pick L R)) (v := a)
    (fun l _ j => Compiles.fixed l 0 (C.answer z u k j))).mono hd

variable {paid : History α}

theorem compiles (z : L.Draw) (u : R.Draw)
    (hm : ∀ k, Measured paid (C.share z u k)) :
    Compiles paid (calls ι) (discrete α (Pick L R)) (C.experiment z u) := by
  exact Choice.compile (fun k _ => hm k) (fun _ hf k _ => C.share_nn z u k hf)
    (fun k _ => C.draw_compiles z u k paid)
    (Compiles.fixed paid (calls ι) (Classical.choice C.exists_pick))

theorem menu (hm : ∀ z u k, Measured paid (C.share z u k)) :
    ∃ (F : Forms α) (b : ℕ), ∀ z u,
      Implements paid (calls ι) b (discrete α (Pick L R)) (C.experiment z u) F := by
  obtain ⟨F,b,hF⟩ := Compiles.family (v := fun a : L.Draw × R.Draw => C.experiment a.1 a.2)
    (fun a => C.compiles _ _ (hm a.1 a.2))
  exact ⟨F, b, fun z u => hF (z,u)⟩

/-- A sufficient memory condition. The four addresses may have been
saved by separate earlier measurements. -/
def HasCorners (paid : History α) (P U V : Finset α) : Prop :=
  P ∈ paid ∧ P ∪ U ∈ paid ∧ P ∪ V ∈ paid ∧ P ∪ U ∪ V ∈ paid

omit [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] in
theorem of_corners (z : L.Draw) (u : R.Draw) (k : W)
    (hd : ∃ a : ℚ, B.prob k = (a : ℝ))
    (hp : HasCorners paid (B.pre k) (cover D.A (L.atoms z k)) (cover D.A (R.atoms u k))) :
    Measured paid (C.share z u k) := by
  obtain ⟨a, ha⟩ := hd
  unfold share Interleave.mass
  rw [ha]
  exact (((Measured.entry hp.2.1).add (Measured.entry hp.2.2.1)).sub
    (Measured.entry hp.1) |>.sub (Measured.entry hp.2.2.2)).scale a

end
end SFM.LiveProgress.Frame.Windows.ProbeLayout
