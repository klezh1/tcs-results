module

public import SFM.FiniteMenuRecurrent
public import SFM.FiniteMenuParcel
public import SFM.PriorFrozenStation

/-!
# Sparse comparison receipts at a station

A new public word respects the stored shifts where those are still
usable. In a quiet visit all the receipts should already be available.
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

namespace File
def StripHistory (S : SideBook G π M h) (u : Desk T G ι C)
    (b : ℕ) (E : Epoch g ι) (f : File s G ι C g) :=
  ∀ W A, f.registers.watch = some W → f.registers.latest = some A →
    ∃ P : MemoryAt.View (target π) b A W,
      P.observed u.paid (retainedRows u E) M ∧
      P.stripsPaid u.paid (retainedRows u E) h M ∧ S.held P u.paid (retainedRows u E)
end File

def Station.QuietStrips :=
  R.picture.stripsPaid u.paid (retainedRows u E) h M ∧
    S.held R.picture u.paid (retainedRows u E)

namespace Station.FrontLaw
variable {R} {l : List (SetAt n)} {r : Reply M.I} (D : R.FrontLaw l r)
  (hf : R.Purchase (front T G C π h) (3/16) l) (B : D.Pilots hf)

def stripService (old : (R.design h).Cell → Option (Fin M.letters))
    (a : D.Word hf → R.Parcel) :=
  ∀ (w : D.Word hf), FiniteMenu.Batch.fixed old w.2.1 → ∀ (m : List (SetAt n)) (q : Finset ι),
    l ++ u.paid ⊆ m → (a w).fixed ⊆ m → q ⊆ D.ν.support →
    (∀ i ∈ q, ¬ B.trials.bad w i) →
    Design.Funded R.center.projection.active (fun i => (π.sample i).val)
      E.restriction.labels m q (a w).pool →
    R.picture.stripsPaid m q h M ∧ S.held R.picture m q

structure SparsePlan where
  old : (R.design h).Cell → Option (Fin M.letters)
  usable : B.usable old
  parcels : D.Word hf → R.Parcel
  serve : D.stripService S hf B old parcels

end Station.FrontLaw
end
end SFM.Prior.Control
