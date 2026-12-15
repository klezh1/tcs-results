module

public import SFM.RelativeGainFront
public import SFM.SlabLocalReceipts

/-!
# Deterministic pressure readings at the decision point
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)

namespace Station
variable (h : Large s n)

theorem front_receipts (hM : M.Sized)
    (hf : (front T G C π h).paid u b E R.nextFile) :
    Receipts M π.sample u hu E (R.design h) R.center.projection.active (R.picture.strips h) :=
  R.receipts _ _ hM (R.front_cuts h hf) (R.front_sparse h hf)

end Station
end
end SFM.Prior.Control
