module

public import SFM.MeasuredSamplePlusPrice
public import SFM.MeasuredSamplePlusSimple

/-!
# Purchasing the deterministic front, transport record and comparisons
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

theorem read_tariff_plus (h : Large s n) {A : Part T G ι C} {l : List (SetAt n)}
    (ha : Model.Visit.height n ≤ M.bound)
    (hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E)
    (hp : (pricePart T G C M π h).paid u b E f)
    (hf : R.Purchase A (3/16) l)
    (more : Reply M.I → List (SetAt n)) (bad : ι → Prop)
    (hlen : ∀ r, ((more r).length : ℝ) ≤ 1/4 * budget π u hu b E f)
    (hbad : (∑ i, (u.rows hu).p i * (if bad i then 1 else 0)) ≤ failure n / 2)
    (save : C g)
    (handle : ∀ v : Desk T G ι C, v.positive → Uniform (M.observation.exactProblem IsSubmodular) π.sample v →
      l ⊆ v.paid → u.paid ⊆ v.paid → (∀ i, 0 < v.weight i → 0 < u.weight i) →
      (∀ i, 0 < v.weight i → ¬bad i ∧
        more (FiniteMenu.observe M.target (π.sample i).val (l ++ u.paid)) ⊆ v.paid) →
      A.paid v b E (Refresh.updated b E f hu K R.center.checked save) →
      (pricePart T G C M π h).paid v b E (Refresh.updated b E f hu K R.center.checked save) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked save)) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  let P := R.reset_view hr
  obtain ⟨Y,D,a,he,hz,hfirst,hstored,hgood⟩ := R.bank P h hp
  have hc := D.board_changes P h he hz
  have hq := hf.margin_card (R.tariff_charge P D h hr
    (fun hh => R.work.watch.mp (hfirst hh)) hstored l.toFinset)
  refine R.read_price_plus B P.projection (P.design h) g.labels (D.board h)
    P.screen.touch (Repair.jumpCap s) l a
    h g.size_le le_rfl hc hstored ha hq hgood more bad hlen hbad save ?_
  intro v z hv hu₀ hl hv' hu' hm' hs hh hx
  exact handle v hv hu₀ hl hv' hu' hm' (hf.bought hv' hl hu')
    (book P h (D := D) he hz hs hh hx (R.reset_watch hr))

end
end SFM.Prior.Control.Station
