module

public import SFM.InternalPriceExchangeForms

/-!
# Charging one internal policy to its actual offered plan

The policy's law and price forms are properties on the retained support.
Their construction precedes the comparison with ordinary potential
gain. In particular, these data are independent of the choice of the
next realized experiment.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels FiniteMenu MeasuredSample Slab SlabSlack
  Movement RelativeGain InformationCost Prior
open scoped Classical
noncomputable section

variable {n : ℕ} {Ω I K : Type} [Fintype K] {ν : SlabSlack.Law Ω}

abbrev Input (n : ℕ) := {f : Finset (Fin n) → ℝ // IsSubmodular f}

structure Reader (P : Global n) (x : Ω → Input n) (h : List (Finset (Fin n)))
    (d : Draw ν I K) (q b : ℕ) where
  policy : Tree P.observation K h q b
  outcome : ∀ o ∈ ν.support, ∀ g : K → ℝ,
    FiniteMenu.Simulation.payoff P.observation (x o).val g policy =
      ∑ j, d.prob o j * g j
  price : Printed P.aggregate h (fun o => (x o).val) d

namespace Reader

variable {P : Global n} {x : Ω → Input n} {h : List (Finset (Fin n))}
  {q b : ℕ} [Fintype Ω] {d : Draw ν I K}

abbrev transcript (A : Reader P x h d q b) :=
  Recorded.recorded x A.policy d A.outcome

variable {ι γ η J L U : Type} {Z : U → Type}
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
  [Fintype η] [LinearOrder γ] [Fintype L] [Fintype U] [∀ j, Fintype (Z j)]
  {M : Layout I ι η} {r : I ↪ γ} {t : Scale ι}
  {H : Family M r t Ω J} {G : Ω → Prop} {label : I → L}
  {s : Budget.Scale} {π : Resample.Law Ω} {X : L → Ω → Bool} {D : Records Ω U Z}
  {d : Draw H.ν I K} (A : Reader P x h d q b)
  {E : Type*} {B σ : Type} [Fintype B]
  (w : Ω → ℝ) (y : Finset (Fin n))
  (next : Physical.Continue Ω (Finset (Fin n)) (Menu.Signs P.I) B K σ P.observation.Label)
  (C : Source H s π G X label D n)
  (f : E → InformationCost.Plan Ω (Finset (Fin n)) (Menu.Signs P.I) (Finset (Fin n))
    B σ (List (Letter (Menu.Signs P.I) B)) P.observation.Label)
  (cost : E → ℕ) (e : E) (c : ℝ)

theorem offered
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < π.p i → 0 < w i)
    (he : f e = Physical.stage (P.observation.exactProblem IsSubmodular) x A.policy w y next)
    (ha : (cost e : ℝ) ≤ Rates.allowance s)
    (hr : ∀ o ∈ H.ν.support, ∀ u ∈ H.ν.support,
      observe P.target (x o).val h = observe P.target (x u).val h)
    (v : Form (Finset (Fin n))) (hv : v ∈ P.aggregate) (sv : v.Supported h)
    (ev : ∀ o ∈ H.ν.support, v.eval (x o).val = H.θ o) :
    Experiment C A.transcript.emission
      (InformationCost.Plan.tests (P.observation.exactProblem IsSubmodular) x f cost h π X D c s.n)
      c e := by
  have hs := A.price.shows A.transcript H.θ s C.size C.cap
    (P.all_grids (Subset.refl _)) hr v hv sv ev
  exact Recorded.physical_experiment (P.observation.exactProblem IsSubmodular)
    x A.policy w y next π X D C
    (fun o ho g => (trial_payoff P.observation IsSubmodular (fun _ _ => True) (x o)
      A.policy g).trans (A.outcome o ho g))
    f cost e c hw hp he ha hs

end Reader
end
end SFM.InternalPrice
