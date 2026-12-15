module
public import SFM.InformationCostGuardSimple
public import SFM.PriorPrice

/-!
# Keeping a price when only low positions change

Updating the latest view need not change the watched view. On this
branch a deterministic list pays for the other parts. Every previously
certified price still applies on the smaller support.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open Kernels PolicyTrace MeasuredSample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  {A : Part T G ι C} {h : Large s n}

local notation "price₀" => (pricePart T G C M π h)
local notation "book₀" => (Part.pair A price₀)
local notation "delayed" => (f.registers.reset (target π) b u.data.past.time (u.rows hu) E)

variable (R : Station (A.pair (pricePart T G C M π h)).inventory M π hn t u hu b E f K)
include R

theorem retained_price (hr : ¬delayed) : (price₀).paid u b E R.nextFile := by
  have hw : R.nextFile.registers.watch = f.registers.watch := ite_eq_right hr
  intro W hW
  exact ((book₀).extract R.work).2 W (hw.symm.trans hW)

theorem buy_pair (B : Type) [Fintype B] (hd : R.Buys A (1/2))
    (hr : ¬delayed) (decode : C g) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  obtain ⟨l,hl⟩ := hd
  refine R.buy_simple B l (hl.cost.trans (mul_le_of_le_one_left
    (budget_nonneg _ _ _ _ _ _) (by norm_num))) decode ?_
  intro v _ hp hl' hs _
  exact ⟨hl.bought hp hl' hs,
    (price₀).extend (R.retained_price hr) rfl rfl rfl rfl rfl (fun _ => id) hp hs⟩

theorem current_pair (hd : R.Buys A (1/2))
    (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) :
    R.current ∧ (book₀).paid u b E R.nextFile := by
  have hp : (book₀).paid u b E R.nextFile :=
    ⟨hd.free ha,R.retained_price (Refresh.inactive _ _ _ _ _ _ ha).2⟩
  exact ⟨fun _ => hp,hp⟩

end
end SFM.Prior.Control.Station
