module

public import SFM.LiveProgressResolve
public import SFM.PriceTransportOutside
public import SFM.RestrictionAuditSignedCenter

/-!
# Exterior tests from stored prices and the ordinary support counter
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n} {b t : ℕ}
    {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {E : Epoch g ι} {f : File s G ι C g}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K)
    {h : Large s n}

namespace Observed
variable {R} (A : R.Observed h)

theorem outside (B : Type) [Fintype B] (hv : A.V.frame.Positive) (hM : M.Ready)
    (hf : (front T G C π h).paid u b E R.nextFile) :
    Receipts.Outside (ha := R.center.admitted) B hv := by
  have rc := R.front_receipts h hM.sized hf
  exact rc.outside (ha := R.center.admitted) B hv A.paid h hM (R.center.routes rc) ⟨A.source⟩

end Observed
end
end SFM.Prior.Control.Station
