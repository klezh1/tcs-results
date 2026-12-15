module

public import SFM.PriceTransportFamily
public import SFM.LiveProgressMenu

/-!
# The exterior price experiment on a live menu

The evidence for a tested price draw includes the ordinary energy
decrease of that experiment. Its size is derived from menu quietness.
No a priori bound on the retained posterior covariance is assumed.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset Slab SlabSlack Movement LiveProgress
open scoped Classical
noncomputable section

variable {α ι σ β Ω J E : Type*} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}

inductive ExteriorTest (s : Budget.Scale) (tests : Tests E) (H : Family D r t Ω J) : Prop where
  | mk {U T L V : Type*} [Fintype U] [Fintype L] [Fintype V]
    {Z : L → Type*} [∀ l, Fintype (Z l)]
    {μ : Resample.Law U} {τ : U → T} {G : U → Prop}
    (d : PairDraw Ω (Option ι)) (h : d.Valid H.ν)
    (M : Ω → ℝ) (hκ : 1 ≤ s.p 1025 * t.κ)
    (hM : ∀ o ∈ H.ν.support, M o ≤ H.M o + s.p 512 * H.B o)
    (hc : ∀ o ∈ H.ν.support, ∀ j, |d.coeff o j| * t.cost (d.left o j) (d.right o j) ≤ M o)
    (hbias : ∀ o ∈ H.ν.support,
      (∑ i, |H.repPrice o i - d.mean o i|) ≤ s.p (-640000000) * M o)
    (hres : ∀ a b : (d.signal h H.θ).State,
      0 < (d.signal h H.θ).joint.p a → 0 < (d.signal h H.θ).joint.p b →
      d.record a.1 a.2 = d.record b.1 b.2 →
      d.left a.1 a.2 = d.left b.1 b.2 ∧ d.right a.1 a.2 = d.right b.1 b.2 ∧
      |d.coeff a.1 a.2 / H.θ a.1 - d.coeff b.1 b.2 / H.θ b.1| ≤ s.p (-640000000))
    (C : Coupling (d.signal h H.θ) μ τ G)
    (X : V → U → Bool) (Y : Option ι → U → Bool)
    (hy : ∀ i a, 0 < (d.signal h H.θ).joint.p a →
      indicator H a.1 i = flag (fun u => Y i u = true) (C.map a))
    (R : Records U L Z) (A : Factors) (hA : GeometryBound s A)
    (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ s.p (-31360000))
    {b m Q : ℝ} (hb : 0 < b) (hb' : b ≤ s.p (-960000))
    (hm : (s.n / s.p 320000) / 2 ≤ m)
    (arc : Option ι → Option ι → ℝ → Prop)
    (hedge : Coupling.Admissible (μ := μ) (G := G) X R A Y arc b m)
    (hconn : ∀ i j, ∃ v, Movement.Path arc i j v)
    (hd : ∀ i j, distance arc i j ≤ t.cost i j) (hQ : Q ≤ s.p 1)
    (hg : tests.tested Q (energy X R b s.n μ.p -
      avg μ (fun a => energy X R b s.n (Resample.kernel μ τ a)))) :
    ExteriorTest s tests H

theorem ExteriorTest.exterior {s : Budget.Scale} {tests : Tests E} {H : Family D r t Ω J}
    (h : ExteriorTest s tests H) (hq : tests.quiet s) :
    ∃ ext : Signal H.ν (Option ι), Nonempty (ext.Exterior t.cost (H.normalized H.repPrice)
      H.outsideW (1 / s.p 32000 ^ 3)) := by
  cases h with
  | mk d hd M hκ hM hc hbias hres C X Y hy R A hA hz hr hb hb' hm arc hedge hconn hcost hQ hg =>
    exact ⟨_, representative H s d hd M hκ hM hc hbias hres C X Y hy R A hA hz hr hb hb' hm
      arc hedge hconn hcost hQ (Tests.tested_bound hq hg)⟩

end
end SFM.PriceTransport
