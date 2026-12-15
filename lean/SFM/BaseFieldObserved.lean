module

public import SFM.BaseFieldPrimaryPortfolio
public import SFM.LiveProgressPortfolio
public import SFM.CenterUpdateOutside
public import SFM.FilterPhysical
public import SFM.SlabLocalCutBill

/-!
# The primary portfolio at a measured station

The filter sweep and the retained prior provide the crossing hypotheses.
Every offered comparison is taken from the same paid pilot pool.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit InformationCost LiveProgress LiveProgress.Reset
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open InternalPrice
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n} {b t : ℕ}
    {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {E : Epoch g ι} {f : File s G ι C g}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K) (h : Large s n)

namespace Observed
variable {R h} (A : R.Observed h)

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h

set_option maxHeartbeats 1800000 in
theorem primary (B : Type) [Fintype B] (hp : A.V.frame.Positive) (hM : M.Ready)
    (hf : (front T G C π h).paid u b E R.nextFile)
    (hfloor : FiniteMenu.Listed M.numbers (Sparse.SceneScale.floor s)⁻¹)
    {a : List (BaseField.Instruction (Fin E.live.size) (P₀).Index)}
    (W : Install.Lookup (P₀).layout.A (expand E.restriction.labels) a u.paid)
    (selected : ∀ w, (D₀).kept P₀ A.V.frame w →
      Nonempty ((D₀).Selected P₀ A.V.frame w (subdivision_pos s n) a W.phase)) :
    Nonempty (A.Primary B hp) := by
  refine (R.front_receipts h hM.sized hf).primary_portfolio (ha := R.center.admitted)
    B hp A.on_rows A.paid h R.center.anchor.slab_count R.center.birth.card
    (R.front_primary h hf) W A.Q (R.factors h) A.sum (R.entry_card h)
    (R.center.anchor.screen.sites R.mark_bound) hM.sized hfloor (A.outside B hp hM hf)
    (strong_at R.center.anchor.screen) (crowded_at R.center.anchor.screen) selected ?_
  intro Z _ _ X sep hsep
  exact E.launch_crossings R.center.admitted
    (R.center.reached R.work.checked R.readout A.cuts) A.V h.bounds
    f.store K R.swept R.work.calibrated
    (fun i hi => R.work.supported i ((u.support hu i).mp hi)) X hp hsep

end Observed
end
end SFM.Prior.Control.Station
