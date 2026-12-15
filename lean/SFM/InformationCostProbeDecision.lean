module
public import SFM.InformationCostProbeCost
public import SFM.RelativeGainLogTrial

/-!
# Testing or taking the first exclusion

The signal log of a slab probe is a function of a trial's public
word. If no affordable trial has sufficient information gain, the
birth forest certifies the list of rows to exclude.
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

theorem trial_gain (G : Global n) (π : Input n ι) (B : Type) [Fintype B]
    (hu : u.positive) (U : E.Standard) (S : SetAt n)
    (hf : Local.family (Fin n) (Fin (slabSize s)) ⊆ G.target) (k : E.initial.Survivor) :
    gain G π hu U S hf k ≤ (testsAt G π.sample B s u hu).gain (trial G π B hu U S hf k) :=
  logTrial_gain G π B s u hu (planned (labels U) S hf k)
    (charge s) (cap s) (time E.scale E.hn)

theorem decision (G : Global n) (π : Input n ι) (B : Type) [Fintype B]
    (hu : u.positive) (U : E.Standard) (R : SlabLocal.Stored n E.initial.Survivor)
    (hgood : ∀ i, 0 < u.weight i → R.Good g.labels U.birth.layout s (U.size g) (table π i))
    (S : SetAt n) (hS : S ∈ u.paid)
    (hbest : ∀ i, 0 < u.weight i → table π i S ≤ table π i R.witness)
    (hv : g.Valid u.weight (target π))
    (hs : g.Separated (distance (u.rows hu) (target π)) (s.p (-32000032)))
    (hc : Current π hu E) :
    (∃ e : TrialAt G π.sample B s u, (testsAt G π.sample B s u hu).profitable s e) ∨
    Nonempty (Check G π hu U S) := by
  by_cases he : ∃ e : TrialAt G π.sample B s u, (testsAt G π.sample B s u hu).profitable s e
  · exact Or.inl he
  refine Or.inr ⟨quiet U R hgood S hS hbest hv hs hc ?_⟩
  intro hf k
  apply le_of_not_gt
  intro hp
  exact he ⟨trial G π B hu U S hf k,hp.trans_le (trial_gain G π B hu U S hf k)⟩

end Probe


end
end SFM.Prior.Control

