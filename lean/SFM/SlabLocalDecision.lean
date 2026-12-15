module

public import SFM.SlabLocalStation
public import SFM.PriorStationDecision

/-!
# Resolving the slab branch before the remaining progress tests

The same supported amount decides whether normalization is legal and
feeds the live slab experiment. The exact branch uses the recorded
incumbent on the original ground.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit LiveProgress LiveProgress.Reset
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b t : ℕ} {ι β : Type} [Fintype ι] [LinearOrder β] {s : Budget.Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    {L : Inventory T G ι C} (R : Station L M π hn t u hu b E f K)
    (reply : LiveProgress.Reply R.center.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : R.center.Thresholds) {r : Fin E.live.size ↪ β}
    {k : R.center.birth.SlotIndex}
    (V : (R.center.reached R.work.checked reply hc).site.Measurements r
      (Design.scale R.center.projection.active k))

theorem decide_live (B : Type) [Fintype B]
    (paid : V.frame.PaidTerms M (fun i => (π.sample i).val) u.paid)
    (data : ∀ hp : V.frame.Positive, V.frame.SlabTest s (testsAt M π.sample B s u hu) →
      V.frame.Data s (testsAt M π.sample B s u hu) hp) :
    Station.decision M B π u hu E := by
  have hs := (paid.theta_aggregate (hn.trans M.ground_le)).mono M.aggregate_in
  rcases live_decision M π.sample B s u hu E R.center.admitted
    (R.center.reached R.work.checked reply hc) V hs
    (fun h => data h (R.slab_test reply hc V B paid h)) with h | h
  · exact .inl ⟨_,h.2⟩
  · exact .inr h

end
end SFM.Prior.Control.Station
