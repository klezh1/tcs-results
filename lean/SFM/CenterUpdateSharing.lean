module

public import SFM.CenterUpdateDesign
public import SFM.CenterUpdateTouch
public import SFM.FiniteMenuFoldStock

/-!
# Sharing the raw birth reference in all installed designs

The primary field table and auxiliary entries depend only on the last
reset. The depths of the sparse coordinate lists are the same even
across resets, although their actual entries may differ.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Watch
open Finset Budget EpochCounts LiveProgress LiveProgress.Reset BaseField RestrictionAudit
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    (W : E.Watch R T Z) (A : E.Palette)
    (hz : (Z.card : ℝ) ≤ s.p 2240000) (hr : ∀ i ∉ Z, R.visit.rep E.order i = i)

theorem flat : Reset.Projection.HighFlat (W.installed A hz hr) :=
  W.absent A hz hr

theorem common {R' T' : E.Row} {Z' : Finset (Index m)} (Y : E.Watch R' T' Z')
    (hz' : (Z'.card : ℝ) ≤ s.p 2240000) (hr' : ∀ i ∉ Z', R'.visit.rep E.order i = i) :
    Reset.Projection.Common (W.installed A hz hr) (Y.installed A hz' hr') :=
  fun h => ⟨A.reference,W.uses A hz hr h,Y.uses A hz' hr' h⟩


end
end SFM.CenterUpdate.Host.Epoch.Watch
