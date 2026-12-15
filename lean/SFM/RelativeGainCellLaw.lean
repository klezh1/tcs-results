module
public import SFM.RelativeGainCanonical
public import SFM.PriceTransportChoice

/-!
# Window selection and the four-corner experiment

Select a window with weight equal to its public activation probability
times its rectangle mass. Then use the ordinary grid sampler in that
window. Both stages define legal fallback behavior at zero mass. Only
the positive retained case requires a specified mixed law.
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

def answer (z : L.Draw) (u : R.Draw) (k : W) : Option (ι × ι) → Pick L R
  | .none => Classical.choice C.exists_pick
  | .some (i,j) => C.encode z u k i j

def draw (z : L.Draw) (u : R.Draw) (k : W) : Goal α (Pick L R) :=
  fun f c => Program.mean f (fun a => c (C.answer z u k a))
    (sample D.A (B.pre k) (L.atoms z k) (R.atoms u k))

def share (_C : B.ProbeLayout h S L R N g) (z : L.Draw) (u : R.Draw) (k : W) (f : Table α) : ℝ :=
  B.prob k * Interleave.mass f (B.pre k) (cover D.A (L.atoms z k)) (cover D.A (R.atoms u k))

def experiment (z : L.Draw) (u : R.Draw) :=
  Choice.select univ (C.share z u) (C.draw z u) (fun _ f => f (Classical.choice C.exists_pick))

omit [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] in
theorem share_nn (z : L.Draw) (u : R.Draw) (k : W) {f : Table α} (hf : IsSubmodular f) :
    0 ≤ C.share z u k f :=
  mul_nonneg (B.nn k) (mass_nonneg hf _ ((C.left u).separate k z))

theorem share_measured (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support) (k : W) :
    (B.tables h).H k o = C.share z u k (A.V o).f / A.θ o := by
  rw [C.recording.measured z u o k]
  change B.prob k / A.θ o * _ = _ * _ / _
  rw [div_mul_eq_mul_div]

theorem draw_scaled (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support)
    (k : W) (f : Pick L R → ℝ) :
    C.share z u k (A.V o).f * C.draw z u k (A.V o).f f =
      B.prob k * (∑ i ∈ (L.atoms z k).toFinset, ∑ j ∈ (R.atoms u k).toFinset,
        weight D.A (A.V o).f (B.pre k) (L.atoms z k) (R.atoms u k) i j *
        f (C.encode z u k i j)) := by
  rw [share, draw, mul_assoc, sample_scaled D.A _ (A.V o).submodular _ ((C.left u).separate k z),
    indexed_grid _ _ _ (C.distinctL z k) (C.distinctR u k)]
  rfl

theorem distribution (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support)
    (f : Pick L R → ℝ) :
    ∑ y, C.recording.chance z u o y * f y =
      (∑ k, (C.share z u k (A.V o).f * C.draw z u k (A.V o).f f) / A.θ o) /
      (B.tables h).volume o := by
  simp only [Recording.chance, div_mul_eq_mul_div, ← sum_div]
  congr 1
  rw [sum_div]
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [C.draw_scaled z u o k f, ← div_mul_eq_mul_div, ← mul_sum, sum_comm]
  apply congrArg (B.prob k / A.θ o * ·)
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, C.picked z u o k hi hj]

theorem payoff (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support) (f : Pick L R → ℝ) :
    C.experiment z u (A.V o).f f = ∑ y, C.recording.chance z u o y * f y := by
  rw [C.distribution, eq_div_iff (C.volume o).ne', mul_comm]
  have hv : (B.tables h).volume o = (∑ k, C.share z u k (A.V o).f) / A.θ o := by
    simp only [Tables.volume, C.share_measured z u o, sum_div]
  rw [hv, div_mul_eq_mul_div, ← sum_div]
  exact congrArg (· / A.θ o) (Choice.scaled _ _ (fun k _ => C.share_nn z u k (A.V o).submodular))

end
end SFM.LiveProgress.Frame.Windows.ProbeLayout
