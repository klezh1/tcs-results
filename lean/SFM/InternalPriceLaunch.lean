module

public import SFM.InternalPriceBundle

/-!
# From the visit journal to the internal experiments

Use the conditional records at launch and the geometric calibration
bounds to obtain all common hypotheses on the two internal readings.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack PriceTransport Movement RelativeGain Ticks Information
open scoped Classical
noncomputable section

variable {α ι σ β Ω J V T : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  [Fintype Ω] [Fintype V] [DecidableEq V]
  {N n : ℕ} {s : Budget.Scale} {Y : History Ω T}
  {X : V → Ω → Bool} {label : α → V} {G : Ω → Prop}
  {R : ∀ l : InformationCost.Levels n, Journal Y X N (InformationCost.unit l)}
  {u : Stop Y} {a : Ω}

theorem Source.of_launch (H : Family D r q Ω J) (A : Launch s R u a G label)
    (ha : 0 < Y.μ.p a)
    (hν : H.ν = Channel.restrict (startLaw u ha) G
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) A.half))
    (hX : ∀ i o, o ∈ H.ν.support →
      Posterior.bit (H.V o).X i = flag (fun x => X (label i) x = true) o)
    (hedge : H.EdgeControl (s.p 32000) (s.p (-31680000)))
    (hcard : (Fintype.card α : ℝ) ≤ s.n)
    (hg : q.g₀⁻¹ ≤ s.p 32000705) (hw : q.w⁻¹ ≤ s.p 31999681)
    (hd : (D.depth : ℝ) ≤ s.p 1) (hR : H.R ≤ s.p 32000390) :
    Source H s (startLaw u ha) G X label
      (Journal.startRecords InformationCost.unit R InformationCost.unit_pos u) n where
  size := A.size
  card := hcard
  cap := cap_bound H s hg hw hd hR
  edges := hedge
  half := A.half
  rejected := A.limit
  retained := hν
  observed := hX
  cover i := A.conditional ha i (D.rep i)

end
end SFM.InternalPrice
