module

public import SFM.RestrictionAuditSignedStock
public import SFM.RestrictionAuditExterior

/-!
# Using an offered signed-pair plan

Payment and gain use the actual offered stage at this boundary. Its
local payoff law, geometry, and normalized-scale form are separate
inputs, each available before the word is realized.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Signed.Reader
open Finset Movement PriceTransport Slab SlabSlack RelativeGain LiveProgress
open Kernels FiniteMenu Prior MeasuredSample
open scoped Classical
noncomputable section

variable {Ω α ι σ β J E L U γ B τ : Type} {Z : U → Type} [Fintype L] [Fintype U]
    [∀ l, Fintype (Z l)] [Fintype α] [Fintype ι] [Fintype σ] [Fintype Ω] [Fintype B]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
    {H : Family D r t Ω J} {s : Budget.Scale} {n q b : ℕ}
    {d : PairDraw (Table γ) (Option ι)} {h : List (Finset (Fin n))}
    {P : Global n} {x : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f}}
    {localCost : Ω → Table γ}
    (A : Reader H.ν x localCost h d P.aggregate P.target q b)
    (w : Ω → ℝ) (y : Finset (Fin n))
    (next : Physical.Continue Ω (Finset (Fin n)) (Menu.Signs P.I) B
      (Code (Finset (Fin n)) (Option ι)) τ P.observation.Label)
    (π : Resample.Law Ω) (G : Ω → Prop) (hG : 0 < prob π.p G)
    (plans : E → InformationCost.Plan Ω (Finset (Fin n)) (Menu.Signs P.I) (Finset (Fin n))
      B τ (List (Letter (Menu.Signs P.I) B)) P.observation.Label)
    (cost : E → ℕ) (e : E)

theorem test (hν : H.ν = Channel.restrict π G hG)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < π.p i → 0 < w i)
    (he : plans e = Physical.stage (P.observation.exactProblem IsSubmodular) x A.policy w y next)
    (hQ : (cost e : ℝ) ≤ s.p 1)
    (hs : ∀ o ∈ H.ν.support, ∀ u ∈ H.ν.support,
      observe P.target (x o).val h = observe P.target (x u).val h)
    (v : Form (Finset (Fin n))) (hv : v ∈ P.aggregate) (sv : v.Supported h)
    (ev : ∀ o ∈ H.ν.support, v.eval (x o).val = H.θ o)
    (hn : s.n = n) (hδ : s.p (-32000321) ≤ t.δ)
    (M : Ω → ℝ) (hκ : 1 ≤ s.p 1025 * t.κ)
    (hM : ∀ o ∈ H.ν.support, M o ≤ H.M o + s.p 512 * H.B o)
    (hc : ∀ o ∈ H.ν.support, ∀ j,
      |d.coeff (localCost o) j| * t.cost (d.left (localCost o) j) (d.right (localCost o) j) ≤ M o)
    (hbias : ∀ o ∈ H.ν.support,
      (∑ i, |H.repPrice o i - d.mean (localCost o) i|) ≤ s.p (-640000000) * M o)
    (X : L → Ω → Bool) (Y : Option ι → Ω → Bool)
    (hy : ∀ i o, o ∈ H.ν.support → indicator H o i = flag (fun a => Y i a = true) o)
    (R : Records Ω U Z) (K : Factors) (hA : GeometryBound s K)
    (hz : 1 / 2 ≤ prob π.p G) (hr : 1 - prob π.p G ≤ s.p (-31360000))
    {c m : ℝ} (hb : 0 < c) (hb' : c ≤ s.p (-960000))
    (hm : (s.n / s.p 320000) / 2 ≤ m)
    (arc : Option ι → Option ι → ℝ → Prop)
    (hedge : LocalAdmissible π X R G K Y arc c m)
    (hconn : ∀ i j, ∃ v, Movement.Path arc i j v)
    (hd : ∀ i j, Movement.distance arc i j ≤ t.cost i j) :
    ExteriorTest.{0,0,0,0,0,0,0,0,0,0,0,0} s
      (InformationCost.Plan.tests (P.observation.exactProblem IsSubmodular)
        x plans cost h π X R c s.n) H := by
  exact exterior π G hG hν A.agrees (A.disclosed hs v hv sv ev) hn
    (P.all_grids (Subset.refl _)) hδ M hκ hM hc hbias X Y hy R K hA hz hr hb hb' hm arc
    hedge hconn hd hQ (A.offered w y next π X R plans cost e c s.n hw hp he)

end
end SFM.RestrictionAudit.Signed.Reader
