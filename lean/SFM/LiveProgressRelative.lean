module

public import SFM.LiveProgressProbe
public import SFM.LiveProgressMenu
public import SFM.RelativeGainScale

/-!
# Common launch distances and the posterior movement of a measured probe

The movement calculation takes place under the ordinary law, including
all erased inputs. The permutation estimate uses its retained part, with
uniform independent permutation tapes. The two descriptions need only
agree on the joint law of the retained input row and the disclosed report.
In particular the distance appearing in every probe is deduced from the
same posterior and hidden sets.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab PressureAssembly RelativeGain Movement InternalPrice.Rates
open scoped Classical
noncomputable section

variable {α ι σ β Ω I W γ δ Y E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame

def distance (A : Frame D r t Ω) (i j : α) :=
  A.ν.mean (fun o => Pressure.disagreement (A.V o).X i j)

namespace Windows.Recording

variable {A : Frame D r t Ω} {B : A.Windows W} {h : A.Positive}
  [Fintype W] [DecidableEq W] {J : I → Type*} {S : ∀ i, A.Setting (J i)}
  {L : Side α ι W γ} {R : Side α ι W δ}
  {N : ℕ} {g : ℝ} [Fintype Y]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  (P : B.Recording h S L R Y N g)

theorem marginal (f : Ω → ℝ) :
    P.law.mean (P.law.conditional (fun o _ => f o)) = A.ν.mean f := by
  have hh := P.law.disintegrate (fun o _ => f o)
  simp only [← sum_mul, Channel.full, one_mul, sum_const, card_univ, nsmul_eq_mul] at hh
  apply mul_left_cancel₀ (show (Fintype.card L.Draw : ℝ) * Fintype.card R.Draw ≠ 0 by positivity)
  rw [SlabSlack.Law.mean, ← sum_coe_sort, hh]
  rfl

theorem launch_distance {U : Type*} [Fintype U] {μ : Resample.Law U} {τ : U → Y}
    {G : U → Prop} {row : U → ↥A.ν.support} {X : α → U → Bool}
    (hr : Realizes μ τ G row P.law)
    (hb : SameBits (μ := μ) (G := G) (row := row) (F := B.tables h) X) :
    RelativeGain.distance μ G X = A.distance := by
  funext i j
  rw [Frame.distance, ← P.marginal, ← hr, RelativeGain.distance, Movement.gap_eq,
    Movement.prob, Movement.retained, avg]
  apply congrArg (· / Movement.prob μ.p G)
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  by_cases hg : G x
  · change _ = _ * (_ * Pressure.disagreement ((B.tables h).X (row x)) i j)
    rw [Pressure.disagreement, hb x hx hg i, hb x hx hg j]
    cases hi : X i x <;> cases hj : X j x <;> simp [flag, hg, hi, hj]
  · simp [flag, hg]

/-- The launch records can be pulled back to the finite space of paths
of this particular test. All ordinary gains count the unconditioned
observations. The bits and the input row need agree only on the retained
part of positive support. -/
inductive Launch (s : Budget.Scale) (T : Tests E) : Prop
  | observe {U V H : Type} [Fintype U] [Fintype V] [Fintype H]
      {Z : H → Type} [∀ l, Fintype (Z l)]
      (μ : Resample.Law U) (τ : U → Y) (G : U → Prop) (row : U → ↥A.ν.support)
      (X : V → U → Bool) (labels : α → V) (words : Records U H Z) (b : ℝ)
      (hb : 0 < b)
      (joint : Realizes μ τ G row P.law)
      (bits : SameBits (μ := μ) (G := G) (row := row) (F := B.tables h)
        (fun i => X (labels i)))
      (loss : 1 - Movement.prob μ.p G ≤ ε s)
      (cover : ∀ i j, LocalCover μ words G (X (labels i)) (X (labels j)) (κ s))
      (tested : T.tested (allowance s) (decrease μ τ X words b s.n))

variable [Fintype I] {s : Budget.Scale} {T : Tests E}

theorem relative (a : P.Launch s T) (hq : T.quiet s) :
    ∃ ω, (P.probe s).Relative A.distance ω ∧ (P.probe s).law.mean ω ≤ 1 / 16 := by
  cases a with
  | observe μ τ G row X labels words b hb joint bits loss cover tested =>
    have hhalf : 1 / 2 ≤ Movement.prob μ.p G := by linarith only [loss, Margin.ε_small s]
    obtain ⟨ω, hc⟩ := RelativeGain.quiet μ τ G X words hb (zero_lt_one.trans_le s.one_le)
      (s.nn _) hhalf loss (Tests.tested_bound hq tested) labels cover
    obtain ⟨hr, hm⟩ := probe_relative (P.probe s) joint bits hc
    rw [P.launch_distance joint bits] at hr
    exact ⟨ω, hr, hm.trans (Margin.probe_mean s)⟩

end Windows.Recording
end Frame
end
end SFM.LiveProgress
