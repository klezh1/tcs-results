module

public import SFM.CenterUpdateSliceBound
public import SFM.CenterUpdateSliceBands
public import SFM.SparseBoardDesign

/-!
# Equivalent sparse rows in changed layouts
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g') {a b : ℝ}

variable {R'' T'' : E.Row} {Z'' : Finset (Index m)} {V : E.Watch R'' T'' Z''}
    {g'' : Ground m} (J'' : Projection V g'')
    {d : ℕ} {k k' k'' : E.SlotIndex}
    (D : Design W.current k n d) (D' : Design Y.current k' n d) (D'' : Design V.current k'' n d)
    (j : Design.Entries (Index m) E.SlotIndex n)
    (i : D.Groups j) (i' : D'.Groups j) (i'' : D''.Groups j)
    (w : Sparse.Parity.Rows (n^2))

open Sparse.Parity
local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "x₀" => number (Prod.snd i) w
local notation "x₁" => number (Prod.snd i') w
local notation "low" => BaseField.Windows.lo H₀ x₀ - H₀/4
local notation "high" => BaseField.Windows.hi H₀ x₀ + H₀/4


structure SameStrip : Prop where
  speed : i.1.val = i'.1.val
  parity : i.2 = i'.2
  band : Bound J J' D D' j.1 low high

namespace SameStrip
theorem refl : SameStrip J J D D j i i w :=
  ⟨rfl,rfl,Bound.refl J D _ _ _⟩

variable {J J' J'' D D' D'' j i i' i'' w} (p : SameStrip J J' D D' j i i' w)

include p
theorem height : D.height j i = D'.height j i' := by
  exact congrArg₂ (fun e v => Sparse.period (Repair.Dyadic.unit d) (e + j.2.1.val) v)
    p.band.sheet.depth p.speed

theorem phaseCount : D.phaseCount j i = D'.phaseCount j i' := by
  exact congrArg₂ (fun e v => 4 * Sparse.quarter (e + j.2.1.val) v * Sparse.refinement d)
    p.band.sheet.depth p.speed

theorem trans (q : SameStrip J' J'' D' D'' j i' i'' w) :
    SameStrip J J'' D D'' j i i'' w := by
  refine ⟨p.speed.trans q.speed,p.parity.trans q.parity,p.band.trans ?_⟩
  rw [p.height,p.parity]
  exact q.band

theorem size : (windowNames J H₀ x₀).length = (windowNames J' H₁ x₁).length := by
  rw [← p.height,← p.parity]
  exact p.band.clean.window_size H₀ x₀

end SameStrip
end
end SFM.LiveProgress.Reset.Projection
