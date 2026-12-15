module

public import SFM.PriceTransportBundle
public import SFM.PriceTransportFibres

/-!
# Price and residual accounting across the occupied bins

Projections of all calibrated pieces are mixed with their measured
caps. A bound on the total absolute bias is preserved with the
same coefficient. The costs add deterministically.
-/

@[expose] public section
namespace SFM.PriceTransport.Bundle
open Finset MeasuredSample MeasuredSample.Mesh MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α β δ ι : Type} [Fintype α] [DecidableEq α] [LinearOrder β] [LinearOrder δ]
    [Fintype ι] [DecidableEq ι] {τ : ℕ → Type}
    [∀ b, Fintype (τ b)] [∀ b, DecidableEq (τ b)]
    {h : History α} {n L R k J P : ℕ} {C : ℝ}
    {S : Finset ℕ} {p : ∀ b, Bin α (τ b) β δ} {a : Bundle.Records τ}
    {site : ∀ b, τ b → ℕ}
    (u : ∀ b ∈ S, Rate (τ b) n L J C)
    (hc : ∀ b ∈ S, (occupied (p b).key).card ≤ P)
    (e : ∀ b, τ b ↪ ι) (hs : Stored S p L R k h a)
    (hj : ∀ b ∈ S, (p b).Journal h (site b))
    {f : Table α} (hf : IsSubmodular f) (ha : Correct S p L f a)

include u hc hf ha

include hs hj in
theorem error :
    (∑ i, |(∑ b ∈ S, Binning.inject (e b) ((p b).prices f) i) -
      Bundle.draw S p e a L J f (Bucket.value (bill S p a L J f) i)|) ≤
      (n : ℝ)^(-C) * bill S p a L J f := by
  have hm (b) (hb : b ∈ S) := (hs.1 b hb).installed.paid (u b hb) (hj b hb)
  have hv (b) (hb : b ∈ S) : Realized (component p e a L J b) f :=
    realized (Marks.project_paid _ _ (hm b hb).paid) hf
  refine Marks.relative (M := amount p a L J)
    (fun b hb => (hm b hb).nonneg f hf) hv (realized (paid u hc e hs hj).paid hf)
    (fun b => Binning.inject (e b) ((p b).prices f)) _ ?_
  intro b hb
  have he := Marks.project_error (some ∘ (e b)) _ (realized (hm b hb).paid hf)
    ((p b).total (a b) L J f) ((p b).prices f)
  refine le_trans ?_ ((hs.1 b hb).installed.error (u b hb) (hj b hb) hf (ha b hb))
  simpa only [Binning.inject,Function.comp_apply,Option.some.injEq,component,amount] using he

variable {Z : Type} [Fintype Z] (M : ∀ b, Z → Finset (τ b))

theorem bound
    (hn : ∀ b ∈ S, (p b).key = CountSort.count (M b))
    (hr : ∀ b ∈ S, Respects (M b) (p b).rep)
    (hk : ∀ b ∈ S, Concentrated (p b).key (p b).rep) :
    bill S p a L J f ≤ maxFactor L J P *
      ((∑ b ∈ S, Travel.mass (p b).rep ((p b).priceVector f)) +
        ∑ b ∈ S, CountSort.energy (M b) ((p b).table f) ((p b).priceVector f)) := by
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun b hb =>
    (ha b hb).uniform_bound (M b) (u b hb) hf (hc b hb) (hn b hb) (hr b hb) (hk b hb)

end
end SFM.PriceTransport.Bundle
