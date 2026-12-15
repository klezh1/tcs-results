module
public import SFM.FilterCommonSafe

/-!
# Reusing the old shifts without resampling

A station's front reply may already have eliminated some rows.
A common phase certified on all retained rows is safe to freeze on
the possibly smaller support of the current reply.
-/

@[expose] public section
namespace SFM.Prior.Control.Station.FrontLaw
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open LiveProgress.Reset LiveProgress.Reset.Projection
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  {R : Station L M π hn t u hu b E f K}
  {h : Large s n} {l : List (SetAt n)} {r : Reply M.I} (D : R.FrontLaw l r)
  (hf : R.Purchase (front T G C π h) (3/16) l)
  (B : D.Pilots hf)
  (Q : ∀ c : (R.design h).Cell, Option ((R.design h).Word c.1 c.2.1))

theorem phase_usable_on (safe : ∀ c a, Q c = some a →
    SafePhase R.picture.projection (R.design h) (fun i => (π.sample i).val) g.labels
      D.ν.support h c.1 c.2.1 c.2.2 a) :
    B.usable (B.freeze Q) := by
  apply B.usable_freeze Q
  intro c a ha o ho
  apply SafePhase.now (h := h) (safe c a ha) (D.values hf).frame o ho
  rw [(D.values hf).table o ho]
  funext S
  rw [FiniteMenu.local_some]
  rfl

theorem phase_usable (safe : ∀ c a, Q c = some a →
    SafePhase R.picture.projection (R.design h) (fun i => (π.sample i).val) g.labels
      (retainedRows u E) h c.1 c.2.1 c.2.2 a) :
    B.usable (B.freeze Q) := by
  apply D.phase_usable_on hf B Q
  intro c a ha
  apply SafePhase.restrict (h := h) (safe c a ha)
  intro o ho
  exact (retained_mem o).mpr ⟨((D.member o).mp ho).1,((D.member o).mp ho).2.1⟩

end
end SFM.Prior.Control.Station.FrontLaw
