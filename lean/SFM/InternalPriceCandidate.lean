module

public import SFM.InternalPriceBoth
public import SFM.RelativeGainCandidate

/-!
# The two internal readers in the common candidate menu

The launch state is the same for both experiments and for every other
candidate. A positive row in its normalized law has positive unnormalized
weight, which is exactly the condition needed by the trace comparison.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels FiniteMenu MeasuredSample Slab SlabSlack Movement
  RelativeGain InformationCost Prior
open scoped Classical
noncomputable section

variable {n q₀ q₁ b₀ b₁ : ℕ} {Ω I K ι γ η J L U : Type} {Z : U → Type}
  [Fintype Ω] [Fintype K] [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
  [Fintype η] [LinearOrder γ] [Fintype L] [Fintype U] [∀ j, Fintype (Z j)]
  {P : Global n} {x : Ω → Input n}
  {M : Layout I ι η} {r : I ↪ γ} {t : Scale ι}
  {H : Family M r t Ω J} {G : Ω → Prop} {label : I → L}
  {s : Budget.Scale} {X : L → Ω → Bool} {D : Records Ω U Z}
  {σ : Type} (B : Type) [Fintype B]
  (T : ℕ) (u : State Ω (Finset (Fin n)) σ) (hu : u.positive)
  (A : Reader P x u.paid (signedRef r H) q₀ b₀)
  (W : Ω → Batch I K)
  (A₁ : Reader P x u.paid (exchange H W) q₁ b₁)
  (C : Source H s (u.rows hu) G X label D n)

theorem allowance_bounded (s : Budget.Scale) : Rates.allowance s ≤ s.n ^ 2 := by
  rw [← Rates.power s]
  exact s.mono (by decide)

include A A₁ C in
theorem Reader.candidates (h₀ : 1 ≤ q₀) (h₁ : 1 ≤ q₁)
    (ha₀ : (q₀ : ℝ) ≤ Rates.allowance s)
    (ha₁ : (q₁ : ℝ) ≤ Rates.allowance s)
    (ht₀ : q₀ + b₀ + 1 ≤ T) (ht₁ : q₁ + b₁ + 1 ≤ T)
    (hr : ∀ o ∈ H.ν.support, ∀ z ∈ H.ν.support,
      observe P.target (x o).val u.paid = observe P.target (x z).val u.paid)
    (v : Form (Finset (Fin n))) (hv : v ∈ P.aggregate) (sv : v.Supported u.paid)
    (ev : ∀ o ∈ H.ν.support, v.eval (x o).val = H.θ o)
    (route : Ω → J → List K)
    (hroute : ∀ o ∈ H.ν.support, ∀ j ∈ H.μ.support,
      Telescopes r (H.V o).f (W o).sites (route o j) (H.b o j) (H.V o).b)
    (hbal : ∀ o ∈ H.ν.support, Balanced (W o) (H.V o).f H.μ (route o))
    (hscale : ∀ o ∈ H.ν.support, ∀ j, |(W o).scalar j| ≤ H.R * H.B o) :
    PhysicalTests.{0,0,0,0,0,0,0,0,0,0,0,0,0} s
      (Candidate.tests (P.observation.exactProblem IsSubmodular) x B s T u hu X D) H := by
  let e₀ := Candidate.physical (P.observation.exactProblem IsSubmodular)
    x B s T u hu A.policy ∅ q₀ le_rfl h₀ (ha₀.trans (allowance_bounded s)) ht₀
  let e₁ := Candidate.physical (P.observation.exactProblem IsSubmodular)
    x B s T u hu A₁.policy ∅ q₁ le_rfl h₁ (ha₁.trans (allowance_bounded s)) ht₁
  exact A.both W A₁ u.weight ∅ (fun _ _ _ _ => ()) (fun _ _ _ _ => ())
    C Candidate.plan Candidate.charge e₀ e₁ (s.p (-960000)) hu.1
    (fun i => (u.support hu i).mp) rfl rfl ha₀ ha₁ hr v hv sv ev (s.positive _)
    route hroute hbal hscale

end
end SFM.InternalPrice
