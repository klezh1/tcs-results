module

public import SFM.CenterUpdateSupport
public import SFM.FrozenBank

/-!
# Geometry installed once at each reset

A palette records the birth reference maps and a choice of suitable
primary ramps at a reset. These choices and the auxiliary maps are
frozen until the next reset. Low-radius sparse sheets are recomputed
from the current list on an epoch-wide mesh.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget EpochCounts LiveProgress LiveProgress.Reset BaseField RestrictionAudit
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Scale} {n m : ℕ}
    (E : Host.Epoch s n (Index m) L Ω)

structure Palette where
  room : Room s (Index m) (mesh s)
  reference : Reset.Projection.Reference m (mesh s)
  allowed : ∀ (R T : E.Row) (Z : Finset (Index m)) (W : E.Watch R T Z),
    (Z.card : ℝ) ≤ s.p 2240000 → (∀ i ∉ Z, R.visit.rep E.order i = i) →
    ∃ S : Bank W.current.G.base (s.p 64) (Repair.Dyadic.unit (mesh s)) (mesh s),
      (∀ j, 4 * s.p (-15872000) < BaseField.span (Repair.Dyadic.unit (mesh s)) j.val →
        ∀ z i, (S j).raw z i = 0) ∧
      (∀ j z i, s.p 2240064 ≤ Fintype.card (Index m) → i ∉ Z → (S j).raw z i = reference j z i)

def palette (h : Room s (Index m) (mesh s)) : E.Palette :=
  ⟨h,(E.frozen_primary (mesh s) h.bins_le).choose,
    (E.frozen_primary (mesh s) h.bins_le).choose_spec⟩

namespace Watch
variable {E} {R T : E.Row} {Z : Finset (Index m)}
    (W : E.Watch R T Z) (A : E.Palette)
    (hz : (Z.card : ℝ) ≤ s.p 2240000) (hr : ∀ i ∉ Z, R.visit.rep E.order i = i)

def installed (A : E.Palette) (hz : (Z.card : ℝ) ≤ s.p 2240000) (hr : ∀ i ∉ Z, R.visit.rep E.order i = i) :
    Design W.current E.slot n (mesh s) :=
  let hd : Repair.Dyadic.Good s (mesh s) := (Repair.Dyadic.choose s).choose_spec
  ⟨E.scale,hd,rfl,W.high_slot.1.le,A.room,(A.allowed R T Z W hz hr).choose,W.auxiliary,
    W.auxiliary_net,fixed_sheets W.current ⟨hd.lower,hd.upper⟩ E.scale A.room.slope_min
      (slope_max _ _) A.room.levels⟩

theorem absent (j : Fin (mesh s + 1)) (h : 4 * s.p (-15872000) <
    BaseField.span (Repair.Dyadic.unit (mesh s)) j.val) (z : RampSlot (Fintype.card (Index m))) (i : Index m) :
    ((W.installed A hz hr).bank j).raw z i = 0 :=
  (A.allowed R T Z W hz hr).choose_spec.1 j h z i

theorem uses (hl : s.p 2240064 ≤ Fintype.card (Index m)) :
    Reset.Projection.Uses (W.installed A hz hr) A.reference :=
  fun j z i hi => (A.allowed R T Z W hz hr).choose_spec.2 j z i hl hi


end Watch
end
end SFM.CenterUpdate.Host.Epoch
