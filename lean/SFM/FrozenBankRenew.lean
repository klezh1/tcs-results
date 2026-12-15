module

public import SFM.FrozenBankPaid
public import SFM.CenterUpdateQuiet

/-!
# Updating primary records at a station

If the watch stays fixed, all addresses agree exactly. Otherwise a
previously paid view and the current view have the same birth law.
On this common geometry the repair theorem prices the newly required
addresses after updating the ordinary cut list.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit InformationCost
open LiveProgress.Reset.Projection
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b t : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u v : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f d : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}
    {X : ι → SetAt n}

namespace MemoryAt.View

variable {A W A' W' : MemoryAt s G ι g} (P : View X b A W)

theorem primary_at (Q : View X b A' W') (he : A.base.μ = A'.base.μ) (h : Large s n) :
    P.primary h = primaryBank (P.project Q he) (P.resident Q he h) g.labels :=
  P.reduce Q he h (fun J D ↦ primaryBank J D g.labels)

theorem same_primary (Q : View X b A' W) (h : Large s n) : P.primary h = Q.primary h := by
  have he := P.same_birth Q
  rw [P.primary_at Q he h]
  exact quiet_bank (P.project Q he) Q.projection (P.resident Q he h) (Q.design h)
    g.labels (P.same_position Q he) (P.same_marks Q) (P.same_bank Q he h)

theorem renew_primary (Q : View X b A' W') (he : A.base.μ = A'.base.μ)
    (ha : A.marks X b = A'.base.old) (h : Large s n) {l : List (SetAt n)}
    (hc : cutSet s g Q.screen.position ⊆ l.toFinset) (hp : P.primary h ⊆ l.toFinset) :
    ((Repair.fresh l (Q.primary h)).length : ℝ) ≤ s.p 18369001 := by
  rw [P.primary_at Q he h] at hp
  exact renew (P.project Q he) Q.projection (P.resident Q he h) (Q.design h)
    g.labels (cutLayout (g := g) Q.screen.position) rfl hc h (P.advance Q ha)
    Q.count (P.common Q he h) (Q.flat h) hp

end MemoryAt.View

namespace Station

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K) (h : Large s n)

theorem quiet_primary (hp : f.PrimaryPaid π h b u)
    (hr : ¬ f.registers.reset (target π) b u.data.past.time (u.rows hu) E) :
    R.picture.primary h ⊆ u.paid.toFinset := by
  obtain ⟨A,P,hP⟩ := hp _ (R.center.anchor.quiet hr)
  rw [← P.same_primary R.picture h]
  exact hP

theorem quiet_primary_reads (hp : f.PrimaryPaid π h b u)
    (hr : ¬ f.registers.reset (target π) b u.data.past.time (u.rows hu) E) :
    R.primaryReads h = [] := by
  have hx : R.picture.primary h ⊆ R.afterCuts.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_append_left _
      (List.mem_toFinset.mp (R.quiet_primary h hp hr hx)))
  rw [primaryReads,List.length_eq_zero_iff.symm,Repair.fresh_length,
    sdiff_eq_empty_iff_subset.mpr hx,card_empty]

theorem repaired_primary (hp : f.PrimaryPaid π h b u)
    {W : MemoryAt s G ι g} (hw : f.registers.watch = some W) :
    ((R.primaryReads h).length : ℝ) ≤ s.p 18369001 := by
  obtain ⟨A,P,hP⟩ := hp W hw
  obtain ⟨_,hm,_,hz⟩ := R.center.ready.previous W hw
  refine P.renew_primary R.picture (P.same.symm.trans hm)
    (P.quiet.marks.symm.trans hz) h R.prior_cuts ?_
  intro x hx
  exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (hP hx)))

end Station
end
end SFM.Prior.Control
