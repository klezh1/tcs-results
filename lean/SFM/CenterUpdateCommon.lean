module

public import SFM.CenterUpdateSharing

/-!
# Sparse slots with unchanged depths and exterior sets
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget EpochCounts LiveProgress LiveProgress.Reset BaseField RestrictionAudit
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Scale} {n m : ℕ}
    (E : Host.Epoch s n (Index m) L Ω) (A : E.Palette)

def heightAt (k : E.SlotIndex) : ℕ :=
  let hd : Repair.Dyadic.Good s (mesh s) := (Repair.Dyadic.choose s).choose_spec
  (Sparse.Grid.choose (ζ := Repair.Dyadic.unit (mesh s))
    ⟨hd.lower,hd.upper⟩ (E.D.radius k.1) E.scale (E.D.high k.1) A.room.slope_min
    (slope_max _ _) A.room.levels).choose

def Row.bundle {E : Host.Epoch s n (Index m) L Ω} (T : E.Row) (k : E.SlotIndex) :=
  T.stack.piece (decks E.D E.first) T.t k.1 k.2

namespace Watch
variable {E A} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    (W : E.Watch R T Z) (A : E.Palette)
    (hz : (Z.card : ℝ) ≤ s.p 2240000) (hr : ∀ i ∉ Z, R.visit.rep E.order i = i)
    (Y : E.Watch R' T' Z') (hz' : (Z'.card : ℝ) ≤ s.p 2240000)
    (hr' : ∀ i ∉ Z', R'.visit.rep E.order i = i)

theorem depth : (W.installed A hz hr).sheets.depth = E.heightAt A := rfl

theorem depth_eq :
    (W.installed A hz hr).sheets.depth = (Y.installed A hz' hr').sheets.depth :=
  (W.depth A hz hr).trans (Y.depth A hz' hr').symm

theorem mem_outside (k : E.SlotIndex) (i : Index m) :
    i ∈ W.current.G.outside k ↔ i ∉ T.bundle k := by
  change i ∈ T.supports.exterior k ↔ _
  unfold Row.supports Names.list Stack.stored
  let : DecidableEq (Index m) := fun _ _ => Classical.propDecidable _
  exact mem_compl

theorem low_outside (k : E.SlotIndex) (he : T.bundle k = T'.bundle k) :
    W.current.G.outside k = Y.current.G.outside k := by
  ext i
  rw [W.mem_outside,Y.mem_outside,he]

theorem on_bundle (k : E.SlotIndex) : (W.current.G.outside k)ᶜ = T.bundle k := by
  ext i
  rw [mem_compl,W.mem_outside,not_not]

end Watch
end
end SFM.CenterUpdate.Host.Epoch
