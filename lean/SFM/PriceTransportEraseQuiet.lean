module
public import SFM.PriceTransportEraseView
public import SFM.FiniteMenuSparsePlan
public import SFM.RelativeGainFree

/-! # An unchanged watch preserves sparse receipts without any new purchases. -/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress.Reset LiveProgress.Reset.Projection
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
variable {h : Large s n} (S : SideBook G π M h)


namespace Station

theorem quiet_strips (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f)
    (hs : S.held R.picture u.paid (retainedRows u E)) (hist : f.StripHistory S u b E) :
    R.QuietStrips S := by
  obtain ⟨_,Y,hr⟩ := R.reused ha
  have hw := R.center.anchor.quiet (fun hk => ha (.inr hk))
  obtain ⟨P,_,hp,_⟩ := hist _ Y hw hr.latest
  exact ⟨P.quiet_strips h R.picture (R.work.recent Y hr.latest) hr.low hp,hs⟩

end Station
end
end SFM.Prior.Control
