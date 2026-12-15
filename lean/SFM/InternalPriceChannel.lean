module

public import SFM.InternalPriceBudget
public import SFM.PriceTransportChannel
public import SFM.RelativeGainProjection

/-!
# The ordinary law for each internal draw

The choice of a hidden event is never passed to the query process.
The ordinary probabilities must be specified on every row. To analyze
a price it suffices to identify them with the price law on the retained
rows alone. The comparison retains the entire recorded experiment.
-/

@[expose] public section
namespace SFM.InternalPrice

open Finset PriceTransport Movement RelativeGain
open scoped Classical
noncomputable section

variable {Ω I K : Type*} {ν : SlabSlack.Law Ω} [Fintype K]

/-- The actual observation and branch probabilities of an experiment.
An ordinary branch may start on a row outside the analysis subset. -/
structure Emission (d : Draw ν I K) where
  record : Ω → K → ℕ
  prob : Ω → K → ℝ
  nonneg : ∀ o j, 0 ≤ prob o j
  total : ∀ o, ∑ j, prob o j = 1
  agrees : ∀ o ∈ ν.support, ∀ j, prob o j = d.prob o j

namespace Emission

variable {d : Draw ν I K} (B : Emission d) (θ : Ω → ℝ)

/-- When the branch probabilities already form a distribution on every
row, use the same formulas even on a zero-mass or excluded row. -/
def same (d : Draw ν I K) (record : Ω → K → ℕ)
    (hn : ∀ o j, 0 ≤ d.prob o j) (ht : ∀ o, ∑ j, d.prob o j = 1) : Emission d where
  record := record
  prob := d.prob
  nonneg := hn
  total := ht
  agrees _ _ _ := rfl

def channel : Channel Ω I where
  n := Fintype.card K
  p o i := B.prob o ((Fintype.equivFin K).symm i)
  nonneg _ _ := B.nonneg _ _
  total o := ((Fintype.equivFin K).symm.sum_comp (B.prob o)).trans (B.total o)
  observation o i := B.record o ((Fintype.equivFin K).symm i)
  value o i := d.reading θ o ((Fintype.equivFin K).symm i)

variable [Fintype Ω] (π : Resample.Law Ω) (G : Ω → Prop)

theorem projection : Projects π ((B.channel θ).full π) Prod.fst :=
  (B.channel θ).law π

/-- Unlike a coupling of two independent samples, this identifies the
same finite outcome and matches the complete transcript partition. -/
def coupling (hG : 0 < Movement.prob π.p G) (hν : ν = Channel.restrict π G hG) :
    Coupling (d.signal θ B.record) ((B.channel θ).full π)
      (B.channel θ).observe ((B.channel θ).event G) where
  map a := (a.1, a.2)
  partition _ _ _ _ := Iff.rfl
  law f := by
    subst ν
    have h := ((B.channel θ).coupling π G hG).law f
    refine Eq.trans ?_ h
    unfold avg
    apply sum_congr rfl
    intro a _
    have he := B.agrees a.1 a.1.property ((Fintype.equivFin K).symm a.2)
    simp only [SlabSlack.Signal.joint, Draw.signal, Channel.signal, channel,
      Channel.coupling, he]

end Emission

end
end SFM.InternalPrice
