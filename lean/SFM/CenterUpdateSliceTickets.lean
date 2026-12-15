module

public import SFM.CenterUpdateSliceOrdinal
public import SFM.FiniteMenuSlot

/-!
# Matching tickets and masks for a harmonized sparse window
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


namespace SameStrip
variable {J J' D D' j i i' w} (p : SameStrip J J' D D' j i i' w)
include p


theorem tick_count :
    Sparse.quarter (D.sheets.depth j.1 + j.2.1.val) i.1.val =
    Sparse.quarter (D'.sheets.depth j.1 + j.2.1.val) i'.1.val :=
  congrArg₂ (fun e v => Sparse.quarter (e + j.2.1.val) v)
    p.band.sheet.depth p.speed

theorem φ (x : Region H₀ i.2 w J.active.layout.q) :
    Sparse.angles (slope (Index m) d) (fraction (Index m) n) (Repair.Dyadic.unit d)
      (D.sheets.depth j.1) (D.sheets.data j.1) j.2 (lift J.active) i.1.val x =
    Sparse.angles (slope (Index m) d) (fraction (Index m) n) (Repair.Dyadic.unit d)
      (D'.sheets.depth j.1) (D'.sheets.data j.1) j.2 (lift J'.active) i'.1.val (p.labels x) := by
  rw [p.labels_val,← p.speed]
  exact p.band.clean.angles_eq D D' j.1 p.band.sheet x j.2 i.1.val i.1.isLt

theorem canonical (A : D.Plans J.active) (B : D'.Plans J'.active) :
    (A j).canonical.strips i w = (B j).canonical.strips i' w :=
  (A j).local_strips (B j) i i' w p.labels p.height p.tick_count p.parity p.q p.φ

theorem masks {A : D.Plans J.active} {B : D'.Plans J'.active}
    (x : (A j).Ticket i w) (y : (B j).Ticket i' w)
    (ht : ((A j).strips i w).get x = ((B j).strips i' w).get y)
    (v : Region H₀ i.2 w J.active.layout.q) :
    (v ∈ (A j).negativeMask i w x ↔ p.labels v ∈ (B j).negativeMask i' w y) ∧
    (v ∈ (A j).positiveMask i w x ↔ p.labels v ∈ (B j).positiveMask i' w y) :=
  (A j).local_masks (B j) i i' w p.labels p.q p.φ x y ht v

theorem mask {A : D.Plans J.active} {B : D'.Plans J'.active}
    (x : (A j).Ticket i w) (y : (B j).Ticket i' w)
    (ht : ((A j).strips i w).get x = ((B j).strips i' w).get y)
    (l : Fin (windowNames J H₀ x₀).length) :
    (windowIso J H₀ x₀ l ∈ (A j).negativeMask i w x ↔
      windowIso J' H₁ x₁ (Fin.cast p.size l) ∈ (B j).negativeMask i' w y) ∧
    (windowIso J H₀ x₀ l ∈ (A j).positiveMask i w x ↔
      windowIso J' H₁ x₁ (Fin.cast p.size l) ∈ (B j).positiveMask i' w y) := by
  rw [← p.labels_ordinal]
  exact p.masks (A := A) (B := B) x y ht _

omit p in
theorem strips_eq {D : Design W.current k n (mesh s)} {D' : Design Y.current k' n (mesh s)}
    {i : D.Groups j} {i' : D'.Groups j}
    (u : SameStrip J J' D D' j i i' w) :
    (strips J D j).strips i w = (strips J' D' j).strips i' w :=
  u.canonical (survey J D) (survey J' D')

end SameStrip
end
end SFM.LiveProgress.Reset.Projection

