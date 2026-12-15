module

public import SFM.FiniteMenuSparsePlan

/-!
# Installing only the words respecting retained shifts

The controller may use a different deterministic invoice for each
word agreeing with the retained shifts. A supported word certifies a
valid fallback invoice for the words that are never sampled.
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
variable {h : Large s n} (S : SideBook G π M h)
namespace Station.FrontLaw
variable {R} {l : List (SetAt n)} {r : Reply M.I} (D : R.FrontLaw l r)
  (hf : R.Purchase (front T G C π h) (3/16) l) (B : D.Pilots hf)

def servesWord (w : D.Word hf) (a : R.Parcel) :=
  ∀ (m : List (SetAt n)) (q : Finset ι),
    l ++ u.paid ⊆ m → a.fixed ⊆ m → q ⊆ D.ν.support →
    (∀ i ∈ q, ¬ B.trials.bad w i) →
    Design.Funded R.center.projection.active (fun i => (π.sample i).val)
      E.restriction.labels m q a.pool →
    R.picture.stripsPaid m q h M ∧ S.held R.picture m q

theorem plan_of_fixed {old : (R.design h).Cell → Option (Fin M.letters)}
    (hc : B.usable old)
    (deliver : ∀ w : D.Word hf, FiniteMenu.Batch.fixed old w.2.1 →
      ∃ a : R.Parcel, D.servesWord S hf B w a) :
    Nonempty (D.SparsePlan S hf B) := by
  obtain ⟨w,hw⟩ := LiveProgress.Site.support (B.patched hc).law
  obtain ⟨a,_⟩ := deliver w (B.agrees hc hw)
  have all (v : D.Word hf) : ∃ e : R.Parcel,
      FiniteMenu.Batch.fixed old v.2.1 → D.servesWord S hf B v e := by
    by_cases h : FiniteMenu.Batch.fixed old v.2.1
    · obtain ⟨e,he⟩ := deliver v h
      exact ⟨e,fun _ => he⟩
    exact ⟨a,fun hv => (h hv).elim⟩
  choose e he using all
  exact ⟨⟨old,hc,e,he⟩⟩

end Station.FrontLaw
end
end SFM.Prior.Control
