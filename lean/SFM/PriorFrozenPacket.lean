module

public import SFM.FiniteMenuLivePacket
public import SFM.PriorFrozen

/-!
# Conditional calibration with previously successful sparse phases

The old batch may have some point masses. We then draw the fresh words
against the old batch actually used and calibrate the resulting list.
No selection from the past is charged again. The score and failure
predicates themselves do not change.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost InternalPrice RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Addr n → ℝ}
  {l : List (Addr n)} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k)) (Y : R.Plans P) (S : Sparse.Subdivision s b)


namespace Launches

variable {R P U Y S} {amount : ℝ} (B : R.Launches P U Y S)
    {old : R.Cell → Option (Fin M.letters)}

def usable (old : R.Cell → Option (Fin M.letters)) :=
  (R.oldBatch P U.frame S B.sized).Certified old

variable (h : B.usable old)

def patched : Packet M ν (R.PilotWord P U) (R.wordSize P U) :=
  (B.primary.batch (subdivision_pos s n)).pilots
    ((R.oldBatch P U.frame S B.sized).force old h)
    (R.freshBatch P U.frame Y S B.sized B.strips B.valid)

theorem unchanged : (B.patched h).bad = B.trials.bad :=
  Batch.same_bad (M := M) (B.primary.batch (subdivision_pos s n))
    (R.oldBatch P U.frame S B.sized)
    (R.freshBatch P U.frame Y S B.sized B.strips B.valid) h

theorem agrees {u : R.PilotWord P U} (hu : u ∈ (B.patched h).law.support) :
    Batch.fixed old u.2.1 :=
  Batch.fixed_on_pilots (M := M) (u := u) (B.primary.batch (subdivision_pos s n))
    (R.oldBatch P U.frame S B.sized)
    (R.freshBatch P U.frame Y S B.sized B.strips B.valid) h hu

end Launches
end
end SFM.LiveProgress.Reset.Design
