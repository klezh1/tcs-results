module

public import SFM.InternalPriceSamplers

/-!
# The two offered plans imply the internal physical certificate

The first policy records the sign of its reported coordinate. Its law
is used with this bit intact. Only the index in the pricing identity
forgets the bit. The second policy reads the two lifted endpoints.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels FiniteMenu MeasuredSample Slab SlabSlack
  Movement RelativeGain InformationCost Prior
open scoped Classical
noncomputable section

variable {n q₀ q₁ b₀ b₁ : ℕ} {Ω I K ι γ η J L U : Type} {Z : U → Type}
  [Fintype Ω] [Fintype K] [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
  [Fintype η] [LinearOrder γ] [Fintype L] [Fintype U] [∀ j, Fintype (Z j)]
  {P : Global n} {x : Ω → Input n} {h : List (Finset (Fin n))}
  {M : Layout I ι η} {r : I ↪ γ} {t : Scale ι}
  {H : Family M r t Ω J} {G : Ω → Prop} {label : I → L}
  {s : Budget.Scale} {π : Resample.Law Ω} {X : L → Ω → Bool} {D : Records Ω U Z}
  {E : Type} {B σ : Type} [Fintype B]
  (A : Reader P x h (signedRef r H) q₀ b₀)
  (W : Ω → Batch I K)
  (B₁ : Reader P x h (exchange H W) q₁ b₁)
  (w : Ω → ℝ) (y : Finset (Fin n))
  (next₀ : Physical.Continue Ω (Finset (Fin n)) (Menu.Signs P.I) B (Reference η I × Bool) σ
    P.observation.Label)
  (next₁ : Physical.Continue Ω (Finset (Fin n)) (Menu.Signs P.I) B (Exchange K I) σ
    P.observation.Label)
  (C : Source H s π G X label D n)
  (f : E → InformationCost.Plan Ω (Finset (Fin n)) (Menu.Signs P.I) (Finset (Fin n))
    B σ (List (Letter (Menu.Signs P.I) B)) P.observation.Label)
  (cost : E → ℕ) (e₀ e₁ : E) (c : ℝ)

include C in
theorem Reader.both
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < π.p i → 0 < w i)
    (he₀ : f e₀ = Physical.stage (P.observation.exactProblem IsSubmodular) x A.policy w y next₀)
    (he₁ : f e₁ = Physical.stage (P.observation.exactProblem IsSubmodular) x B₁.policy w y next₁)
    (ha₀ : (cost e₀ : ℝ) ≤ Rates.allowance s)
    (ha₁ : (cost e₁ : ℝ) ≤ Rates.allowance s)
    (hr : ∀ o ∈ H.ν.support, ∀ u ∈ H.ν.support,
      observe P.target (x o).val h = observe P.target (x u).val h)
    (v : Form (Finset (Fin n))) (hv : v ∈ P.aggregate) (sv : v.Supported h)
    (ev : ∀ o ∈ H.ν.support, v.eval (x o).val = H.θ o)
    (hc : 0 < c) (route : Ω → J → List K)
    (hroute : ∀ o ∈ H.ν.support, ∀ j ∈ H.μ.support,
      Telescopes r (H.V o).f (W o).sites (route o j) (H.b o j) (H.V o).b)
    (hbal : ∀ o ∈ H.ν.support, Balanced (W o) (H.V o).f H.μ (route o))
    (hscale : ∀ o ∈ H.ν.support, ∀ j, |(W o).scalar j| ≤ H.R * H.B o) :
    PhysicalTests.{0,0,0,0,0,0,0,0,0,0,0,0,0} s
      (InformationCost.Plan.tests (P.observation.exactProblem IsSubmodular) x f cost h π X D c s.n)
      H := by
  have h₀ := A.offered w y next₀ C f cost e₀ c hw hp he₀ ha₀ hr v hv sv ev
  have h₁ := B₁.offered w y next₁ C f cost e₁ c hw hp he₁ ha₁ hr v hv sv ev
  exact .run (V := L) (L := U) (Z := Z) C A.transcript.untag W B₁.transcript
    h₀ h₁ hc route hroute hbal hscale

end
end SFM.InternalPrice
