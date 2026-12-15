module

public import SFM.LiveProgressExposure
public import SFM.LiveProgressFields

/-!
# The decision at a checked history

A single finite menu covers the tested price readings, recorded
permutation probes and slab experiments. The reference order and every
setting of each probe belong to a common catalog. The retained law and
world-dependent normalization are shared as well.

The conclusion is a pointwise exact incumbent on the retained support,
or a menu entry whose ordinary gain exceeds its query allowance times
the target rate. We do not divide by the measured scale until its
positive sign is known. Construction of these local data along an
entire policy is a separate obligation.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack
noncomputable section

variable {α ι σ β Ω E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame
variable (A : Frame D r t Ω) (s : Budget.Scale) (T : Tests E)

/-- Local data at positive scale. These hypotheses require neither an
estimate on the maximum slack nor an upper bound on experiment gains. -/
inductive Data (h : A.Positive) : Prop
  | history {I F : Type} [Fintype I] [Fintype F] [Nonempty F] [DecidableEq F]
      {J : I → Type} (S : ∀ i, A.Setting (J i)) (G : Geometry D t A.p F)
      (J₀ : Ω → ℝ) (L : ℝ)
      (cost : ∀ i j, t.cost i j ≤ G.cost i j)
      (calibration : A.Calibration s)
      (sizes : A.Sizes s G)
      (exposure : A.Exposure s S G L)
      (reference : A.reference.PriceTests s T h)
      (prices : ∀ i, (S i).PriceTests s T h)
      (slabs : A.SlabTest s T)
      (primary : A.Primary s T h S J₀)
      (sparse : A.SparsePart s T h S J₀)

variable {s T}

theorem not_quiet {h : A.Positive} (P : A.Data s T h) : ¬T.quiet s := by
  intro hq
  cases P with
  | history S G J₀ L cost calibration sizes exposure reference prices slabs primary sparse =>
    obtain ⟨R⟩ := reference.certify hq sizes (exposure.reference h) exposure.tariff
    have Z (i) := (prices i).certify hq sizes (exposure.setting h i) exposure.tariff
    exact impossible primary sparse slabs hq cost calibration R (fun i => (Z i).some)

/-- A single deterministic entry of the menu suffices, even if the
evidence compared a large number of different lotteries. -/
theorem progress {h : A.Positive} (ha : T.admissible s) (P : A.Data s T h) :
    ∃ e, 1 ≤ T.allowance e ∧ (T.allowance e : ℝ) ≤ s.n ^ 2 ∧ T.profitable s e :=
  T.choice s ha (A.not_quiet P)

theorem alternative (hs : A.CommonSign) (ha : T.admissible s)
    (P : ∀ h : A.Positive, A.Data s T h) :
    (∀ o ∈ A.ν.support, (A.V o).U = (A.V o).f (A.V o).X) ∨
      ∃ e, 1 ≤ T.allowance e ∧ (T.allowance e : ℝ) ≤ s.n ^ 2 ∧ T.profitable s e := by
  rcases A.dichotomy hs with he | h
  · exact Or.inl he
  · exact Or.inr (A.progress ha (P h))

/-- Transfer the exact branch back to the original ground set. The
incumbent can be outside the current minor. It is the same paid set on
every retained input, while the designated minimizer can be different. -/
theorem decision {γ : Type*} (hs : A.CommonSign) (ha : T.admissible s)
    (P : ∀ h : A.Positive, A.Data s T h)
    (z : Finset γ) (f : Ω → Finset γ → ℝ) (offset : Ω → ℝ) (x : Ω → Finset γ)
    (hx : ∀ o ∈ A.ν.support, IsMinimizer (f o) (x o))
    (hval : ∀ o ∈ A.ν.support, (A.V o).f (A.V o).X = f o (x o) - offset o)
    (hu : ∀ o ∈ A.ν.support, (A.V o).U = f o z - offset o) :
    (∀ o ∈ A.ν.support, IsMinimizer (f o) z) ∨
      ∃ e, 1 ≤ T.allowance e ∧ (T.allowance e : ℝ) ≤ s.n ^ 2 ∧ T.profitable s e :=
  (A.alternative hs ha P).imp_left (A.minimizer z f offset x hx hval hu)

end Frame
end
end SFM.LiveProgress
