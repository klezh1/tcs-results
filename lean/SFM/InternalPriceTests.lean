module

public import SFM.InternalPricePath
public import SFM.InternalPriceChannel
public import SFM.RelativeGainScale

/-!
# The two internal experiments at a live history

A test is charged its actual ordinary-posterior potential decrease, with
bits and frozen records pulled to the full space of experiment outcomes.
Both readings share the same launch data. No posterior error or price
covariance estimate is assumed of either reading.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack PriceTransport Movement RelativeGain
open scoped Classical
noncomputable section

variable {α ι σ β Ω J V L K E : Type*} {Z : L → Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  [Fintype Ω] [Fintype L] [∀ l, Fintype (Z l)] [Fintype V]
  {n : ℕ} (H : Family D r q Ω J) (s : Budget.Scale) (π : Resample.Law Ω) (G : Ω → Prop)
  (X : V → Ω → Bool) (label : α → V) (R : Records Ω L Z)

/-- Launch data, common to all internal experiments. The last condition
refers only to a record in the *initial* history. -/
structure Source (n : ℕ) : Prop where
  size : s.n = n
  card : (Fintype.card α : ℝ) ≤ s.n
  cap : priceCap H ≤ s.p 32001000
  edges : H.EdgeControl (Rates.k s) (Rates.τ s)
  half : 1 / 2 ≤ prob π.p G
  rejected : 1 - prob π.p G ≤ Rates.ε s
  retained : H.ν = Channel.restrict π G (by linarith only [half])
  observed : ∀ i o, o ∈ H.ν.support →
    Posterior.bit (H.V o).X i = flag (fun a => X (label i) a = true) o
  cover : ∀ i, LocalCover π R G (X (label i)) (X (label (D.rep i))) (Rates.κ s)

variable {H s π G X label R}
  (S : Source H s π G X label R n)
  [Fintype K] {d : Draw H.ν α K} (B : Emission d) (tests : LiveProgress.Tests E)
  (b : ℝ)

/-- A record of an actual test, its query allowance and the potential
drop that it registers under the ordinary prior. -/
structure Experiment (e : E) : Prop where
  resolves : d.Resolves H.θ (Rates.priceGrid s S.size S.cap) B.record
  allowance : (tests.allowance e : ℝ) ≤ Rates.allowance s
  gain : decrease ((B.channel H.θ).full π) (B.channel H.θ).observe
    (bits Prod.fst X) (pull Prod.fst R) b s.n ≤ tests.gain e

variable {B tests b}

theorem Experiment.reading {e : E} (F : Experiment S B tests b e)
    (hb : 0 < b) (quiet : tests.quiet s) {target : Ω → α → ℝ}
    (hd : d.Spec H.θ target (priceCap H)) :
    Nonempty ((d.signal H.θ B.record).Internal (H.normalized target)
      H.insideW ((1 / Rates.k s ^ 3) / 2)) := by
  let ch := B.channel H.θ
  let C := B.coupling H.θ π G (by linarith only [S.half]) S.retained
  let Y := fun i => bits (Prod.fst : ch.State → Ω) X (label i)
  have hbits : SameBits (H := H) C Y :=
    fun i a _ => S.observed i a.1 a.1.property
  refine certified_draw d B.record _ hd F.resolves (priceCap_nonneg H) C Y hbits
    (s.nn _) (s.nn _) S.edges (s.nn 672000) ?_ ?_
    (complete (ch.full π) (pull Prod.fst R)) ?_ ?_
    (Rates.small s (Rates.precision s S.size S.cap S.card) S.cap (priceCap_nonneg H))
  · rw [Channel.event_prob]
    exact S.half
  · rw [Channel.event_prob]
    exact S.rejected
  · exact fun i => (B.projection H.θ π).covered (S.cover i)
  · change avg (ch.full π) (spent (ch.full π) ch.observe
      (complete (ch.full π) (pull Prod.fst R))) ≤ Rates.gain s
    simp only [avg, RelativeGain.spent_eq]
    exact entropy_of_quiet s tests quiet e F.allowance (ch.full π) ch.observe
      (pull Prod.fst R) (bits Prod.fst X) hb F.gain

/-- Assemble both internal readings with the independently proved
exterior reading. The two indices may refer to different experiments. -/
theorem Source.signals {ext : Signal H.ν (Option ι)}
    (hext : Nonempty (ext.Exterior q.cost (H.normalized H.repPrice) H.outsideW
      (1 / Rates.k s ^ 3)))
    (B₀ : Emission (reference H)) (W : Ω → Batch α K)
    (B₁ : Emission (exchange H W)) {e₀ e₁ : E}
    (F₀ : Experiment S B₀ tests b e₀) (F₁ : Experiment S B₁ tests b e₁)
    (hb : 0 < b) (quiet : tests.quiet s)
    (route : Ω → J → List K)
    (hr : ∀ o ∈ H.ν.support, ∀ j ∈ H.μ.support,
      Route D.A (W o).sites D.order (H.π o j) (route o j))
    (h : ∀ o ∈ H.ν.support, Balanced (W o) (H.V o).f H.μ (route o))
    (hc : ∀ o ∈ H.ν.support, ∀ j, |(W o).scalar j| ≤ H.R * H.B o) :
    Nonempty (H.Signals (Rates.k s)) := by
  obtain ⟨hr₀⟩ := F₀.reading S hb quiet (reference_spec H)
  obtain ⟨hr₁⟩ := F₁.reading S hb quiet (routed_exchange r H W route hr h hc)
  exact ⟨⟨ext, _, _, hext.some, hr₀, hr₁⟩⟩

end
end SFM.InternalPrice
