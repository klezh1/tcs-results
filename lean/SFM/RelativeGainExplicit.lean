module
public import SFM.RelativeGainCellCompile
public import SFM.FiniteMenuMass

/-!
# Explicit length of the committed window experiment

The first draw spends one ratio bit per available window. Its continuation
is a bisection of the two atom lists. Both stages work for any larger menu
and any longer paid history. No first reply is needed at launch.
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
open Kernels FiniteMenu.Simulation

def bits (ι W : Type) [Fintype ι] [Fintype W] : ℕ :=
  2 * Nat.clog 2 (Fintype.card ι) + Fintype.card W

variable {F : Forms α} (hF : rectForms α ⊆ F)
include hF

theorem draw_policy (z : L.Draw) (u : R.Draw) (k : W) (paid : History α) :
    ∃ p : Tree (FiniteMenu.menu F) (Pick L R) paid (calls ι)
        (2 * Nat.clog 2 (Fintype.card ι)),
      ∀ f, IsSubmodular f → ∀ v : Pick L R → ℝ,
        FiniteMenu.Simulation.payoff (FiniteMenu.menu F) f v p = C.draw z u k f v := by
  let p := MeasuredSample.sample D.A hF (B.pre k) (L.atoms z k) (R.atoms u k) paid
  let a : (l : Log (FiniteMenu.menu F)) → Option (ι × ι) →
      Tree (FiniteMenu.menu F) (Pick L R) (addresses paid l) 0 0 :=
    fun _ i => .output (C.answer z u k i)
  have h₁ := Nat.clog_mono_right 2 (List.Nodup.length_le_card (C.distinctL z k))
  have h₂ := Nat.clog_mono_right 2 (List.Nodup.length_le_card (C.distinctR u k))
  have hq : 0 + (4 * SampleGrid.depth (L.atoms z k) (R.atoms u k) + 4) ≤ calls ι := by
    unfold SampleGrid.depth calls
    omega
  have hb : 0 + SampleGrid.depth (L.atoms z k) (R.atoms u k) ≤ 2 * Nat.clog 2 (Fintype.card ι) := by
    unfold SampleGrid.depth
    omega
  refine ⟨widen (MeasuredSample.bind p a) hq hb, ?_⟩
  intro f hf v
  rw [payoff_widen, payoff_bind _ f v p a (fun i => v (C.answer z u k i)) (by intros; rfl)]
  exact MeasuredSample.sample_eq D.A hF _ hf (B.pre k) ((C.left u).separate k z) paid

theorem experiment_policy (z : L.Draw) (u : R.Draw) (paid : History α)
    (w : W → Form (Finset α)) (hm : FiniteMenu.masses w ⊆ F)
    (hs : ∀ k, (w k).Supported paid)
    (he : ∀ k f, (w k).eval f = C.share z u k f) :
    ∃ p : Tree (FiniteMenu.menu F) (Pick L R) paid (calls ι) (bits ι W),
      ∀ f, IsSubmodular f → ∀ v : Pick L R → ℝ,
        FiniteMenu.Simulation.payoff (FiniteMenu.menu F) f v p = C.experiment z u f v := by
  let p := FiniteMenu.sample w F hm hs
  choose a ha using fun (l : Log (FiniteMenu.menu F)) k =>
    C.draw_policy hF z u k (addresses paid l)
  let k : (l : Log (FiniteMenu.menu F)) → Option W →
      Tree (FiniteMenu.menu F) (Pick L R) (addresses paid l) (calls ι)
        (2 * Nat.clog 2 (Fintype.card ι)) :=
    fun l x => x.elim (.output (Classical.choice C.exists_pick)) (a l)
  refine ⟨MeasuredSample.bind (d := calls ι) (q := 0) p k, ?_⟩
  intro f hf v
  let m : Option W → ℝ := fun x => x.elim (v (Classical.choice C.exists_pick))
    (fun j => C.draw z u j f v)
  have hk : ∀ l x, FiniteMenu.Simulation.payoff (FiniteMenu.menu F) f v (k l x) = m x := by
    intro l x
    cases x with
    | none => rfl
    | some j => exact ha l j f hf v
  have hn : ∀ j, 0 ≤ (w j).eval f := fun j => by rw [he]; exact C.share_nn z u j hf
  refine (payoff_bind _ f v p k m hk).trans ((FiniteMenu.sample_payoff w F hm hs f hn m).trans ?_)
  have ht : 0 ≤ ∑ j, C.share z u j f := sum_nonneg fun j _ => C.share_nn z u j hf
  simp only [he, experiment, Choice.select]
  rcases ht.eq_or_lt with hh | hh
  · rw [ite_eq_right (not_lt.mpr hh.ge), ite_eq_left hh.symm]
    rfl
  · rw [ite_eq_left hh, ite_eq_right hh.ne']
    rfl

theorem provided (z : L.Draw) (u : R.Draw) (paid : History α)
    (w : W → Form (Finset α)) (hm : FiniteMenu.masses w ⊆ F)
    (hs : ∀ k, (w k).Supported paid)
    (he : ∀ k f, (w k).eval f = C.share z u k f) :
    Implements paid (calls ι) (bits ι W) (discrete α (Pick L R)) (C.experiment z u) F := by
  intro G hG l hl
  obtain ⟨p,hp⟩ := C.experiment_policy (hF.trans hG) z u l w (hm.trans hG)
    (fun k i hi => hs k i (fun a => hi (hl a))) he
  exact ⟨fun _ => p, fun _ => Safe.discrete p, hp⟩

end
end SFM.LiveProgress.Frame.Windows.ProbeLayout
