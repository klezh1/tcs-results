module

public import SFM.CenterUpdateSliceOrdinal
public import SFM.FrozenBankCompatible

/-!
# The common coordinates of sparse windows with different supports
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


/-- The stored part of a window is independent of its fresh sparse support.
The slot can gain new labels and may have a different strip partition. -/
structure CommonStrip : Prop where
  speed : i.1.val = i'.1.val
  parity : i.2 = i'.2
  depth : D.sheets.depth j.1 = D'.sheets.depth j.1
  clean : Clean J J' low high
  fixed : clean.Fixed D D'

namespace CommonStrip

theorem refl : CommonStrip J J D D j i i w :=
  ⟨rfl,rfl,rfl,Clean.refl J _ _,Clean.Fixed.refl J D _ _⟩

variable {J J' J'' D D' D'' j i i' i'' w} (p : CommonStrip J J' D D' j i i' w)

theorem of_same (h : SameStrip J J' D D' j i i' w) :
    CommonStrip J J' D D' j i i' w :=
  ⟨h.speed,h.parity,h.band.sheet.depth,h.band.clean,h.band.fixed⟩

include p

theorem height : D.height j i = D'.height j i' :=
  congrArg₂ (fun e v => Sparse.period (Repair.Dyadic.unit d) (e + j.2.1.val) v)
    p.depth p.speed

theorem phaseCount : D.phaseCount j i = D'.phaseCount j i' :=
  congrArg₂ (fun e v => 4 * Sparse.quarter (e + j.2.1.val) v * Sparse.refinement d)
    p.depth p.speed

theorem trans (q : CommonStrip J' J'' D' D'' j i' i'' w) :
    CommonStrip J J'' D D'' j i i'' w := by
  have hq : ∃ C : Clean J' J'' low high, C.Fixed D' D'' := by
    rw [p.height,p.parity]
    exact ⟨q.clean,q.fixed⟩
  obtain ⟨C,hC⟩ := hq
  exact ⟨p.speed.trans q.speed,p.parity.trans q.parity,p.depth.trans q.depth,
    p.clean.trans C,p.fixed.trans hC⟩

theorem size : (windowNames J H₀ x₀).length = (windowNames J' H₁ x₁).length := by
  rw [← p.height,← p.parity]
  exact p.clean.window_size H₀ x₀

def labels : Region H₀ i.2 w J.active.layout.q ≃ Region H₁ i'.2 w J'.active.layout.q :=
  p.clean.reindex p.height (congrArg (fun u => number u w) p.parity)

theorem labels_val (x : Region H₀ i.2 w J.active.layout.q) :
    (p.labels x).val = (p.clean.localEquiv x).val :=
  p.clean.reindex_val p.height (congrArg (fun u => number u w) p.parity) x

theorem labels_ordinal (l : Fin (windowNames J H₀ x₀).length) :
    p.labels (windowIso J H₀ x₀ l) = windowIso J' H₁ x₁ (Fin.cast p.size l) :=
  p.clean.reindex_ordinal p.height (congrArg (fun u => number u w) p.parity) p.size l

theorem q (x : Region H₀ i.2 w J.active.layout.q) :
    J.active.layout.q x = J'.active.layout.q (p.labels x) := by
  rw [p.labels_val]
  exact p.clean.q_eq x

theorem both (x : Region H₀ i.2 w J.active.layout.q)
    (u : Core (Index m) d ⊕ Sparse.Slot (Fintype.card (Index m))) :
    D.both J.active u x = D'.both J'.active u (p.labels x) := by
  rw [p.labels_val]
  exact p.clean.signed_eq D D' p.fixed x u

theorem q_eq (l : Fin (windowNames J H₀ x₀).length) :
    J.active.layout.q (windowIso J H₀ x₀ l) =
    J'.active.layout.q (windowIso J' H₁ x₁ (Fin.cast p.size l)) := by
  rw [← p.labels_ordinal]
  exact p.q _

theorem stored_eq (l : Fin (windowNames J H₀ x₀).length)
    (u : Core (Index m) d ⊕ Sparse.Slot (Fintype.card (Index m))) :
    D.both J.active u (windowIso J H₀ x₀ l) =
    D'.both J'.active u (windowIso J' H₁ x₁ (Fin.cast p.size l)) := by
  rw [← p.labels_ordinal]
  exact p.both _ u

end CommonStrip
end
end SFM.LiveProgress.Reset.Projection
