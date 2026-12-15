module

public import SFM.RestrictionAuditLocalEdge
public import SFM.RestrictionAuditExteriorGrid

/-!
# An exterior test on an actual experiment word

This joins the separately checked sampling and geometry obligations
at the ordinary launch law. The test gain is the energy decrease for
the complete experiment trace, with the original journal and ordinary
row weights. Neither an extra price oracle nor a latent flag is observed.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Signed
open Finset Movement PriceTransport Slab SlabSlack RelativeGain LiveProgress
open Kernels FiniteMenu
open scoped Classical
noncomputable section

variable {Ω W I : Type} [Fintype Ω] [Fintype W] (π : Resample.Law Ω) (G : Ω → Prop)
    (hG : 0 < prob π.p G)

theorem couple [DecidableEq I] (P : Signed Ω I W) (θ : Ω → ℝ) {ν : SlabSlack.Law Ω}
    (hν : ν = Channel.restrict π G hG) :
    ∃ C : Coupling (P.draw.signal (P.valid ν) θ) (combine π P.law)
      Prod.snd (fun a => G a.1), ∀ a, (C.map a).1 = a.1.val := by
  subst ν
  exact ⟨P.coupling π G hG θ, fun _ => rfl⟩

variable {α ι σ β J E L U Q γ : Type} {Z : U → Type} [Fintype L] [Fintype U]
    [∀ l, Fintype (Z l)] [Fintype α] [Fintype ι] [Fintype σ] [Fintype Q]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
    {H : Family D r t Ω J} {s : Budget.Scale} {tests : Tests E}
    {P : Signed Ω (Option ι) W} {d : PairDraw (MeasuredSample.Table γ) (Option ι)}
    {x : Ω → MeasuredSample.Table γ} {n : ℕ}
    {F K : Finset (Form Q)} {actual : Ω → Q → ℝ}

theorem exterior (hν : H.ν = Channel.restrict π G hG)
    (he : P.Agrees H.ν x d) (hp : P.Paid H.ν H.θ F K actual)
    (hn : s.n = n) (hg : grid F (n ^ 10) (n ^ 202) ⊆ K)
    (hδ : s.p (-32000321) ≤ t.δ)
    (M : Ω → ℝ) (hκ : 1 ≤ s.p 1025 * t.κ)
    (hM : ∀ o ∈ H.ν.support, M o ≤ H.M o + s.p 512 * H.B o)
    (hc : ∀ o ∈ H.ν.support, ∀ j,
      |d.coeff (x o) j| * t.cost (d.left (x o) j) (d.right (x o) j) ≤ M o)
    (hbias : ∀ o ∈ H.ν.support,
      (∑ i, |H.repPrice o i - d.mean (x o) i|) ≤ s.p (-640000000) * M o)
    (X : L → Ω → Bool) (Y : Option ι → Ω → Bool)
    (hy : ∀ i o, o ∈ H.ν.support → indicator H o i = flag (fun a => Y i a = true) o)
    (R : Records Ω U Z) (A : Factors) (hA : GeometryBound s A)
    (hz : 1 / 2 ≤ prob π.p G) (hr : 1 - prob π.p G ≤ s.p (-31360000))
    {b m price : ℝ} (hb : 0 < b) (hb' : b ≤ s.p (-960000))
    (hm : (s.n / s.p 320000) / 2 ≤ m)
    (arc : Option ι → Option ι → ℝ → Prop)
    (hedge : LocalAdmissible π X R G A Y arc b m)
    (hconn : ∀ i j, ∃ v, Movement.Path arc i j v)
    (hd : ∀ i j, Movement.distance arc i j ≤ t.cost i j) (hQ : price ≤ s.p 1)
    (htest : tests.tested price (decrease (combine π P.law) Prod.snd
      (RelativeGain.bits Prod.fst X) (pull Prod.fst R) b s.n)) :
    ExteriorTest.{0,0,0,0,0,0,0,0,0,0,0,0} s tests H := by
  obtain ⟨C,hC⟩ := couple π G hG P H.θ hν
  have proj := combine_fst π P.law
  have hm₀ (o) (ho : o ∈ H.ν.support) : 0 ≤ M o := by
    exact nonneg_of_mul_nonneg_right ((sum_nonneg fun _ _ => abs_nonneg _).trans
      (hbias o ho)) (s.positive _)
  have cap (o) (ho : o ∈ H.ν.support) (w) (hw : 0 < (P.law o).p w) :=
    (he.pos_cap t.cost ho (hc o ho) hw).trans (cap_ratio H s hκ M hM o ho)
  refine ExteriorTest.mk P.draw (P.valid H.ν) M hκ hM
    (fun o ho => he.cap t.cost ho (hm₀ o ho) (hc o ho))
    ?_ (hp.resolution t hn hg hδ H.θ_pos cap)
    C (RelativeGain.bits Prod.fst X) (RelativeGain.bits Prod.fst Y) ?_
    (complete (combine π P.law) (pull Prod.fst R)) A hA ?_ ?_ hb hb' hm arc
    (hedge.lift proj) hconn hd hQ ?_
  · intro o ho
    simp only [he.mean o ho]
    exact hbias o ho
  · intro i a _
    change _ = flag (fun o => Y i o = true) (C.map a).1
    rw [hC]
    exact hy i _ a.1.property
  · rw [proj.probability]; exact hz
  · rw [proj.probability]; exact hr
  · rw [← complete_decrease] at htest
    exact htest

end
end SFM.RestrictionAudit.Signed
