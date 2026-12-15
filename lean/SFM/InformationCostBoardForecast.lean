module

public import SFM.InformationCostBoardFeedback
public import SFM.InformationCostForecast
public import SFM.CenterUpdateForecast
public import SFM.SlabLocalStored
public import SFM.CenterUpdateBoard

/-!
# The birth forest measured at the first quiet decision

The posterior is still ordinary. The width sample gives the tail
guarantee at its sampled address and at any better paid incumbent.
Distances are checked on the present representatives.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost FilterTail FiniteMenu
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type} [Fintype ι]
    {s : Scale} {π : Input n ι} {u : Node T ι H} {g : Ground n}
    {G : Global n} {hu : u.positive}
    {E : CenterUpdate.Host.Epoch s n (Index g.size) (Index n) ι}

namespace Probe

def table (π : Input n ι) (i : ι) := (π.sample i).val

def loss (π : Input n ι) (U : E.Standard) (B : SetAt n) :=
  U.loss g (table π) (fun i => table π i B)

def labels (U : E.Standard) := birthLabels g.labels U.birth.layout (U.size g)

def gain (G : Global n) (π : Input n ι) (hu : u.positive)
    (U : E.Standard) (B : SetAt n)
    (hf : Local.family (Fin n) (Fin (slabSize s)) ⊆ G.target)
    (k : E.initial.Survivor) :=
  drop (u.rows hu) (bits (target π)) ((source T ι H).words (bits (target π)) s n T u)
    (s.p (-960000)) s.n (fun i => planLog (table π i) u.paid (planned (labels U) B hf k))

def Check (G : Global n) (π : Input n ι) (hu : u.positive) (U : E.Standard) (B : SetAt n) :=
  SlabVisit (table π) (bits (target π)) (source T ι H) G.target s n T (s.p (-960000))
    u hu (loss π U B)

def Current (π : Input n ι) (hu : u.positive) (E : CenterUpdate.Host.Epoch s n
    (Index g.size) (Index n) ι) :=
  E.first.Fresh ((EpochCounts.Ground.names g).first (bits (target π)) (u.rows hu)) (s.p (-4))

theorem upper (U : E.Standard) (hf : Current π hu E)
    (k : E.initial.Survivor) (e : Index n × Index n) (he : e ∈ U.forest g k) :
    FilterEpoch.born (u.rows hu) (bits (target π)) e ≤ edgeCap s := by
  change distance (u.rows hu) (target π) e.1 e.2 ≤ _
  rw [distance_eq]
  exact U.birth.forest_cap (fun i => (.inr (g.rep i) : Index n))
    ((EpochCounts.Ground.names g).first (bits (target π)) (u.rows hu))
    hf (bits (target π)) (fun _ => rfl) k e he

def quiet (U : E.Standard) (R : SlabLocal.Stored n E.initial.Survivor)
    (hgood : ∀ i, 0 < u.weight i → R.Good g.labels U.birth.layout s (U.size g) (table π i))
    (B : SetAt n) (hB : B ∈ u.paid)
    (hbest : ∀ i, 0 < u.weight i → table π i B ≤ table π i R.witness)
    (hv : g.Valid u.weight (target π))
    (hs : g.Separated (distance (u.rows hu) (target π)) (s.p (-32000032)))
    (hc : Current π hu E)
    (hq : ∀ hf k, gain G π hu U B hf k ≤ probeAllowance s) :
    Check G π hu U B := by
  refine SlabVisit.supported (labels U) (U.forest g) B hB E.slab_budget ?_ (U.count g)
    (FilterSweep.Control.ordinary_floor E.scale hv (fun i => (u.support hu i).mp) hs)
    (upper U hc) hq
  intro i hi
  have h := (u.support hu i).mp hi
  exact (hgood i h).decrease (hbest i h)

end Probe

end
end SFM.Prior.Control

