module

public import SFM.PriorDisplay
public import SFM.MeasuredSamplePlusSimple
public import SFM.MeasuredSamplePlusTariff

/-!
# A single physical plan for the three purchases

Each positive completion has all the requested addresses as well
as the stored price. The deterministic lookup depends only on the
signs at the first batch of addresses. The two alarm contributions
are charged at the preceding, unconditioned posterior.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}


variable {h : Large s n} {A : Part T G ι C}
variable {l : List (SetAt n)}


namespace Station
variable (R : Station (records A M π h).inventory M π hn t u hu b E f K)
include R

theorem acquire (B : Type) [Fintype B] (hm : M.Ready) (save : C g) (hp : R.restock)
    (ha : Refresh.active π b u.data.past.time (u.rows hu) E f) :
    ∃ p : Refresh.CachePlan ι B M (C g), R.bought p := by
  obtain ⟨l,hf,hs⟩ := R.purchase_extra hp ha
  obtain ⟨more,bad,hc,hb,he⟩ := hs.physical
  by_cases hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E
  · refine R.read_tariff_plus B h hm.setup hr R.recorded.2 hf more bad hc hb save ?_
    intro v hv hu' hl hv' hz ho hx ht _
    have hw := he v hv hu' hl hv' hz ho
    exact ⟨⟨hx,A.extend hw rfl rfl rfl rfl rfl (fun _ => id) (List.Subset.refl _) (fun _ => id)⟩,ht⟩
  · refine R.buy_simple_plus B hf more bad hc hb save ?_
    intro v hv hu' hl hv' hz ho hx _
    have hw := he v hv hu' hl hv' hz ho
    refine ⟨⟨hx,A.extend hw rfl rfl rfl rfl rfl (fun _ => id) (List.Subset.refl _) (fun _ => id)⟩,?_⟩
    exact (pricePart T G C M π h).extend (R.retained_price hr) rfl rfl rfl rfl rfl
      (fun _ => id) hv' hz

end Station
end
end SFM.Prior.Control
