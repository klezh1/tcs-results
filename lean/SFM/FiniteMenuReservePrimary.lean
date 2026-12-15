module

public import SFM.FiniteMenuSparsePlan
public import SFM.FilterPrimaryPanel
public import SFM.FilterPrimaryPlan

/-!
# Paying for the primary experiments on a front reply
-/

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
variable {h : Large s n}
namespace Station.FrontLaw
variable {R} {l : List (SetAt n)} {r : Reply M.I} (D : R.FrontLaw l r)
  (hf : R.Purchase (front T G C π h) (3/16) l) (B : D.Pilots hf)

def primaryService (w : D.Word hf) (a : R.Parcel) :=
  ∀ (m : List (SetAt n)) (q : Finset ι),
    l ++ u.paid ⊆ m → a.fixed ⊆ m → q ⊆ D.ν.support →
    (∀ i ∈ q, ¬ B.trials.bad w i) →
    Design.Funded R.center.projection.active (fun i => (π.sample i).val)
      E.restriction.labels m q a.pool →
    R.picture.primaries m q h M

theorem reserve_primary (hM : M.Ready) (hist : f.PrimaryHistory h π M u b E)
    (w : D.Word hf) : ∃ a : R.Parcel, D.primaryService hf B w a := by
  obtain ⟨I⟩ := D.primary_plan hist hf
  have hs := MemoryAt.View.size (A := f.registers.visit u.data.past.time (u.rows hu) E)
  obtain ⟨F⟩ := B.primary.invoice (subdivision_pos s n) w.1 hs I.changed h R.picture.birth.card
    (subdivision_le h) (R.picture.screen.sites R.picture.count) hM.sized hM.packet
  refine ⟨⟨B.primary.pool (subdivision_pos s n) w.1 hs I.changed,
    F.fixed,F.fits,F.steps,F.cost,F.bound,fun hc => F.price.trans (I.price hc)⟩,?_⟩
  intro m q hl read hr good fund
  have hq : q ⊆ retainedRows u E := by
    rw [R.kept_rows]
    exact hr.trans D.sub
  exact portable_panel R.picture.projection (R.design h) M (fun i => (π.sample i).val)
    g.labels B w hs I.changed F h g.size_le hr hl good fund (List.Subset.refl _) read
    (fun a ha => PortablePrimary.restrict (I.old a ha) (List.Subset.trans prev_paid hl) hq)

end Station.FrontLaw
end
end SFM.Prior.Control
