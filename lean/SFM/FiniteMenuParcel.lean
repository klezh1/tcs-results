module

public import SFM.FiniteMenuStationWords
public import SFM.EpochCountsJoint

/-!
# One component of a comparison purchase

Both components fit an absolute installation bound. Once the first
cache has been installed each component also obeys its own fraction
of the current refresh tariff.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open BaseField FiniteMenu
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)

structure Parcel where
  pool : List (Instruction (Fin E.live.size) R.center.projection.active.Index)
  fixed : List (SetAt n)
  fits : Schedule.Fits pool M
  steps : (pool.length:ℝ) ≤ s.p 31999825
  cost : (Schedule.cost pool n:ℝ) ≤ s.p 31999840
  bound : (fixed.length:ℝ) ≤ s.p 31999758
  price : f.cache ≠ none →
    (fixed.length:ℝ) + (Schedule.cost pool n:ℝ) ≤ 1/8 * budget π u hu b E f

end
end SFM.Prior.Control.Station
