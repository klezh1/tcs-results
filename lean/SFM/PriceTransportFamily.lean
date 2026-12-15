module

public import SFM.PriceTransportExterior
public import SFM.PriceTransportScale

/-!
# An exterior signal for the common slack estimate

The same signal is used in the ordinary gain calculation and the retained
price calculation. The bounds on the price cap are unnormalized. The
only assumption on the accuracy of the observation metadata is that
matching transcripts determine the sampled endpoints and a small cell
for the ratio of the signed coefficient to the measured scale.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset Slab SlabSlack Movement
open scoped Classical
noncomputable section

variable {α ι σ β Ω J U T L V : Type*} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}

variable (H : Family D r t Ω J) (s : Budget.Scale)

/-- Only the price and measured-budget terms are needed to bound the
normalized cap. The two unused terms of the common scale are nonnegative. -/
theorem cap_ratio (hκ : 1 ≤ s.p 1025 * t.κ) (M : Ω → ℝ)
    (hM : ∀ o ∈ H.ν.support, M o ≤ H.M o + s.p 512 * H.B o) :
    ∀ o ∈ H.ν.support, M o ≤ s.p 1025 * H.θ o := by
  intro o ho
  have hm := (Transport.W_nonneg t.nonneg (balanced_total (H.V o).g)).trans (H.calibrated o ho)
  have hl := mul_nonneg t.w_pos.le (sum_nonneg (s := univ)
    (fun i _ => (H.V o).width_nonneg i))
  have he := mul_nonneg t.g₀_pos.le (sum_nonneg (s := univ)
    (fun i _ => (H.V o).endpoint_nonneg i))
  unfold Family.θ Visit.theta
  linarith only [hM o ho, mul_le_mul_of_nonneg_right hκ hm,
    mul_le_mul_of_nonneg_right (s.mono (show (512 : ℤ) ≤ 1025 by decide)) (H.nonneg o ho),
    mul_nonneg (s.nn 1025) hl, mul_nonneg (s.nn 1025) he]

/-- The fixed dummy has bit zero, so its centered observable is zero. -/
def indicator (o : Ω) (i : Option ι) :=
  augment (fun j => Posterior.bit (H.V o).X (D.leader j)) i

theorem centered (o : Ω) (i : Option ι) :
    H.outsideW o i = H.ν.mean (fun w => indicator H w i) - indicator H o i := by
  cases i
  · simp [Family.outsideW, indicator, augment, SlabSlack.Law.mean]
  · rfl

variable [Fintype U] [Fintype L] [Fintype V] {Z : L → Type*} [∀ l, Fintype (Z l)]
  {μ : Resample.Law U} {τ : U → T} {G : U → Prop}

theorem representative (d : PairDraw Ω (Option ι)) (h : d.Valid H.ν)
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
    (hg : energy X R b s.n μ.p - avg μ (fun a => energy X R b s.n (Resample.kernel μ τ a))
      ≤ s.p 64 / s.n * Q) :
    Nonempty ((d.signal h H.θ).Exterior t.cost (H.normalized H.repPrice)
      H.outsideW (1 / s.p 32000 ^ 3)) := by
  have hn := zero_lt_one.trans_le s.one_le
  have hm' := witness_count s hm
  have hcap := cap_ratio H s hκ M hM
  have ha := d.accurate h H.θ H.repPrice M H.θ_pos (s.nn _) hbias hcap
  have hp := d.precise h H.θ hres
  have hpair := d.pair h H.θ t.cost M H.θ_pos hc hcap
  refine C.exterior X R A hb hn ((s.positive _).trans_le hm') hz hr
    (hg.trans (gain_bound s hQ)) Y (indicator H) H.outsideW hy (centered H) arc hedge hconn hd
    (s.nn 1025) ha hp (fun a _ => hpair a) ?_
  refine exterior_budget s ?_ ?_ (s.nn _) le_rfl
    (motion_budget s hA hb' hm' (s.nn _) le_rfl (s.nn _) le_rfl)
  · rw [s.mul]
    exact s.mono (by decide)
  · exact (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 32 by norm_num) (s.nn _)).trans
      (s.step_le (by decide))

end
end SFM.PriceTransport
