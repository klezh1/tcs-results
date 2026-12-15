module

public import SFM.MeasuredSampleVisitStation
public import SFM.PriorPriceStock
public import SFM.RepairVisitCharge

/-!
# Paying for the marked epoch and a transport reset together

A successful reset purchases a deterministic part and the transport
stamp retained in the price inventory. The initial bank is paid only
on the first reset of the epoch.
-/

@[expose] public section
namespace SFM.Prior.Control.Station

open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open Kernels MeasuredSample PriceTransport
open CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
  (B : Type) [Fintype B]

theorem read_tariff (h : Large s n) (A : Part T G ι C)
    (ha : Model.Visit.height n ≤ M.bound)
    (hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E)
    (hp : (pricePart T G C M π h).paid u b E f)
    (hb : R.Buys A (1/2)) (save : C g)
    (handle : ∀ v : Desk T G ι C, v.positive → u.paid ⊆ v.paid →
      (∀ i, 0 < v.weight i → 0 < u.weight i) →
      A.paid v b E (Refresh.updated b E f hu K R.center.checked save) →
      (pricePart T G C M π h).paid v b E (Refresh.updated b E f hu K R.center.checked save) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked save)) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  let P := R.reset_view hr
  obtain ⟨l,hpurch⟩ := hb
  obtain ⟨Y,D,a,he,hz,hfirst,hstored,hgood⟩ := R.bank P h hp
  have hc := D.board_changes P h he hz
  have hq := hpurch.plus_half (R.tariff_charge P D h hr
    (fun hh => R.work.watch.mp (hfirst hh)) hstored l.toFinset)
  refine R.read_price B P.projection (P.design h) g.labels (D.board h)
    P.screen.touch (Repair.jumpCap s) l.toFinset a
    h g.size_le le_rfl hc (hpurch.card (by norm_num)) hstored ha hq hgood save ?_
  intro v z hv hv' hu' hs hh hx
  refine handle v hv hv' hu' (hpurch.bought hv' ?_ hu') ?_
  · exact fun _ h => List.mem_toFinset.mp (hh.paid (List.mem_toFinset.mpr h))
  · exact book P h (D := D) he hz hs hh hx (R.reset_watch hr)

end
end SFM.Prior.Control.Station

