module

public import SFM.RelativeGainShelves
public import SFM.FrozenBankCoverage

/-!
# The deterministic part of a station's inventory

The entering physical history now supplies all threshold cuts and
the masks for primary and sparse readings. The price stamp and its
calibration use the separate randomized purchase.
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

def front (T : ℕ) (G : Grid s n) (C : Ground n → Type)
    (π : Input n ι) (h : Large s n) : Part T G ι C :=
  ((cutPart T G C π).pair (primaryPart T G C π h)).pair (SparseStock.part G h π T C)

namespace Station
variable (h : Large s n) {v : Desk T G ι C}

theorem front_cuts (hf : (front T G C π h).paid v b E R.nextFile) :
    R.center.cuts ⊆ v.paid.toFinset :=
  (R.center.saved_iff R.center.anchor.chosen).mp hf.1.1

theorem front_primary (hf : (front T G C π h).paid v b E R.nextFile) :
    (R.design h).primary_paid R.center.projection.active E.restriction.labels v.paid :=
  R.primary_supported h hf.1.2

theorem front_sparse (hf : (front T G C π h).paid v b E R.nextFile) :
    (R.design h).Paid R.center.projection.active (R.picture.strips h)
      E.restriction.labels v.paid :=
  R.design_paid h hf.1.1 (SparseStock.paid R h hf.2)

end Station
end
end SFM.Prior.Control
