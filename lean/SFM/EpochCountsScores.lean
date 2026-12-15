module

public import SFM.FiniteMenuSceneReads
public import SFM.FiniteMenuTrialControl

/-!
# A paid public vector of scene scores

Each accepted scene contributes its two measured forms to one vector.
Rejected entries use zero forms from the same finite menu. The vector
works for all underlying tables and all common additive offsets.
-/

@[expose] public section
namespace SFM.FiniteMenu.Trial
open Finset Kernels BaseField FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {n r : ℕ} {G : Global n} {paid : List (Addr n)} {d : ℝ}

def Formula (G : Global n) (paid : List (Addr n)) (d : ℝ)
    (value : (Addr n → ℝ) → ℝ → ℝ) :=
  ∃ M L : Form (Addr n), M ∈ G.aggregate ∧ L ∈ G.aggregate ∧
    M.Supported paid ∧ L.Supported paid ∧
    ∀ f off, M.eval f + L.eval f / d = value f off

theorem bundle (enabled : Fin r → Prop) (value : Fin r → (Addr n → ℝ) → ℝ → ℝ)
    (ha : Listed G.numbers d) (hv : ∀ j, enabled j → Formula G paid d (value j)) :
    ∃ p : Scores G.aggregate G.numbers r, ∀ j, enabled j →
      (p.M j).Supported paid ∧ (p.L j).Supported paid ∧
        ∀ f off, (p.M j).eval f + (p.L j).eval f / (p.a j : ℝ) = value j f off := by
  obtain ⟨a,ha,rfl⟩ := ha
  have h (j : Fin r) : ∃ M L : Form (Addr n), M ∈ G.aggregate ∧ L ∈ G.aggregate ∧
      (enabled j → M.Supported paid ∧ L.Supported paid ∧
        ∀ f off, M.eval f + L.eval f / (a:ℝ) = value j f off) := by
    by_cases hj : enabled j
    · obtain ⟨M,L,hM,hL,h⟩ := hv j hj
      exact ⟨M,L,hM,hL,fun _ => h⟩
    · have hz := G.sums_in (G.measured_sums G.zero_in)
      exact ⟨_,_,hz,hz,fun h => (hj h).elim⟩
  choose M L hM hL h using h
  exact ⟨⟨M,L,fun _ => a,hM,hL,fun _ => ha⟩,h⟩

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l : List ι}
    {T : R.Design l} {proj : Finset α → Addr n} {t : Instruction α ι → ℝ}

theorem of_scene (hm : Nonempty (T.Measured P proj G paid t)) (d : ℝ) :
    Formula G paid d (fun f off =>
      T.M (fun U => f (proj U)-off) P t + T.L (fun U => f (proj U)-off) t / d) := by
  obtain ⟨m⟩ := hm
  refine ⟨m.M,m.L,m.memM,G.sums_in m.memL,m.paidM,m.paidL,?_⟩
  intro f off
  rw [m.exactM f off,m.exactL f off]

end
end SFM.FiniteMenu.Trial
