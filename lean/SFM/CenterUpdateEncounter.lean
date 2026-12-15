module

public import SFM.CenterUpdatePrices
public import SFM.LiveProgressStamp
public import SFM.PriorPart

/-!
# Calibrating a retained observation from the public watch record

The controller's nested-ground invariant and the two class injections
force the current restriction to agree with the one at the last reset.
The stored sampler now gives both the transport certificate and its
pilot bound at every retained input.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n} {b t : ℕ}
    {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {E : Epoch g ι} {f : File s G ι C g}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K)
    {h : Large s n} (p : Price M π h b R.center.anchor.old)

theorem price (hp : (pricePart T G C M π h).paid u b E R.nextFile) :
    ∃ p : Price M π h b R.center.anchor.old, p.Paid u E :=
  hp _ R.center.anchor.chosen

include p in
theorem unchanged_ground : R.center.anchor.old.E.live = E.live := by
  by_cases hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E
  · rw [R.center.anchor.reset_now hr]
    rfl
  · have hp : MemoryAt.View (target π) b R.center.anchor.old R.center.anchor.old := by
      exact p.last
    exact hp.same_live R.picture (R.work.nested _ (R.center.anchor.quiet hr))

variable (reply : LiveProgress.Reply R.center.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : R.center.Thresholds) (r : Fin E.live.size ↪ ℕ)

local notation "V₀" => Center.reached R.center R.work.checked reply hc
local notation "t₀" => Reset.Design.scale R.center.projection.active R.center.birth.slot
local notation "w₀" => Reset.Design.both (R.design h) R.center.projection.active

theorem agreement :
    ∃ e, p.agrees R.center t₀ e w₀ ((V₀).site.visit r) :=
  p.last.evaluates R.picture h (R.unchanged_ground p) (V₀).site r

end
end SFM.Prior.Control.Station
