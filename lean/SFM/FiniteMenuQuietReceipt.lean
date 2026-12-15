module

public import SFM.FiniteMenuReservePrimary

/-!
# The two stored panels on an unchanged watch

The retained set is nonempty at every actual station. This recovers
both portions of the previous archive without an extra query.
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
namespace Station

include R in
theorem comparison_history (hJ : (S.archive.part T C).paid u b E f) :
    f.PrimaryHistory h π M u b E ∧ f.StripHistory S u b E := by
  have live : (retainedRows u E).Nonempty := by
    rw [R.kept_rows]
    exact LiveProgress.Site.support _
  constructor
  · intro W A hw ha
    obtain ⟨P,_,pri,_⟩ := hJ W A hw ha live
    exact ⟨P,pri⟩
  · intro W A hw ha
    obtain ⟨P,obs,_,str,side⟩ := hJ W A hw ha live
    exact ⟨P,obs,str,side⟩

theorem free_comparisons (hJ : (S.archive.part T C).paid u b E f)
    (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f)
    (hp : (front T G C π h).paid u b E R.nextFile)
    (preserve : f.StripHistory S u b E → R.QuietStrips S) :
    (S.archive.part T C).paid u b E R.nextFile := by
  obtain ⟨hist,prev⟩ := R.comparison_history S hJ
  apply (S.archive.now R).mpr
  intro _
  have val := R.readings (List.Subset.refl _) (R.front_cuts h hp) (Finset.Subset.refl _) R.readout
  exact ⟨Design.source_of _ _ val (List.Subset.refl _) R.kept_rows.subset,
    R.primary_free hist ha,preserve prev⟩

end Station
end
end SFM.Prior.Control
