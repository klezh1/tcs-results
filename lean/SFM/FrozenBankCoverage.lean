module

public import SFM.FrozenBankPart
public import SFM.FrozenBankExterior
public import SFM.FilterMeshPaid
public import SFM.LiveProgressMeasure

/-!
# Every physical address needed by the current design is paid

Primary stock is read from the saved watch. Sparse stock is read from
the slot shelves and the ordinary position cuts. The conclusions expose
the precise address hypotheses used by the active probes.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b t : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u v : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K) (h : Large s n)

theorem all_strips_paid (hc : R.nextFile.CutsPaid π b v)
    (hp : ∀ w, R.picture.slot h w ⊆ v.paid.toFinset) (w : MemoryAt.Position G g) :
    Strips.slotStock (R.picture.strips h)
      (RelativeGain.Masks.project E.restriction.labels R.center.projection.active.layout.A) w ⊆
        v.paid.toFinset := by
  have ht : R.center.cuts ⊆ v.paid.toFinset :=
    (R.center.saved_iff R.center.anchor.chosen).mp hc
  exact (Reset.Projection.shelved R.picture.projection (R.picture.design h) g.labels
    (cutLayout (g := g) R.picture.screen.position) rfl w).trans (union_subset (hp w) ht)

theorem design_paid (hc : R.nextFile.CutsPaid π b v)
    (hp : ∀ w, R.picture.slot h w ⊆ v.paid.toFinset) :
    (R.design h).Paid R.center.projection.active (R.picture.strips h)
      E.restriction.labels v.paid := by
  intro j i u hu'
  exact (Strips.slotStock_all (R.picture.strips h)
    (RelativeGain.Masks.project E.restriction.labels R.center.projection.active.layout.A)
    j i hu').trans (R.all_strips_paid h hc hp j.1)

theorem primary_supported (ha : R.nextFile.PrimaryPaid π h b v) :
    (R.design h).primary_paid R.center.projection.active E.restriction.labels v.paid := by
  obtain ⟨A,P,hP⟩ := ha _ R.center.anchor.chosen
  rw [P.same_primary R.picture h] at hP
  exact Reset.Projection.covers R.picture.projection (R.picture.design h) g.labels hP

end
end SFM.Prior.Control.Station
