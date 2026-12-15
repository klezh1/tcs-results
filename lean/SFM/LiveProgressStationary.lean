module

public import SFM.LiveProgressQuiet
public import SFM.LiveProgressPhase
public import SFM.CenterUpdateCommon
public import SFM.FrozenBankQuiet

/-!
# Persistence throughout one fixed reset

The low supports may change even between quiet visits. A sheet
persists whenever its particular underlying support persists.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset Sparse CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Repair.Dyadic
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (A : E.Palette) (hz : (Z.card : ℝ) ≤ s.p 2240000)
    (hr : ∀ i ∉ Z, R.visit.rep E.order i = i) (f : E.SlotIndex)

theorem fixed_scaled :
    W.current.G.scaled f = fun i j => E.D.radius f.1 * R.visit.raw i j := rfl

include J J'

theorem constant_positions (hp : W.position = Y.position) : W.current.q = Y.current.q := by
  funext x
  rcases x with (_|_)|a
  · exact J.pins.1.trans J'.pins.1.symm
  · exact J.pins.2.trans J'.pins.2.symm
  rw [← W.physical,← Y.physical,hp]

theorem constant_data (hp : W.position = Y.position)
    (he : W.current.G.outside f = Y.current.G.outside f) :
    (W.installed A hz hr).sheets.data f = (Y.installed A hz hr).sheets.data f := by
  refine unchanged_data W.current Y.current f ((W.installed A hz hr).sheets.grid f)
    ((Y.installed A hz hr).sheets.grid f) rfl he ?_ (congrFun (W.depth_eq A hz hr Y hz hr) f)
    ?_ (initial_metric W Y f rfl)
  · rw [constant_positions J J' hp]
    exact congrArg (fun d => edge d Y.current.q)
      ((fixed_scaled (W := W) f).trans (fixed_scaled (W := Y) f).symm)
  · exact (show exposed W.current = E.line.intervals.exposed Z (s.p (-31360000)) from rfl).trans
      (show exposed Y.current = E.line.intervals.exposed Z (s.p (-31360000)) from rfl).symm

end
end SFM.LiveProgress.Reset.Projection
