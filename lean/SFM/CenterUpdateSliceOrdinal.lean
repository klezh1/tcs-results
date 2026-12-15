module

public import SFM.CenterUpdateSliceStrip

/-!
# The ordinals and physical labels of corresponding sparse windows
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


namespace Clean
variable {J J'} {a b : ℝ} {z v : ℤ}
    (C : Clean J J' (BaseField.Windows.lo a z - a/4) (BaseField.Windows.hi a z + a/4))
    (h : a = b) (hz : z = v)

include C h hz in
def reindex : BaseField.Windows.Region a z J.active.layout.q ≃
    BaseField.Windows.Region b v J'.active.layout.q := by
  subst b v
  exact C.localEquiv

theorem reindex_val (x : BaseField.Windows.Region a z J.active.layout.q) :
    (C.reindex h hz x).val = (C.localEquiv x).val := by
  subst b v
  rfl

theorem reindex_ordinal (hs : (windowNames J a z).length = (windowNames J' b v).length)
    (l : Fin (windowNames J a z).length) :
    C.reindex h hz (windowIso J a z l) = windowIso J' b v (Fin.cast hs l) := by
  subst b v
  exact C.ordinal a z l

end Clean

namespace SameStrip
variable {J J' D D' j i i' w} (p : SameStrip J J' D D' j i i' w)
include p

def labels : Region H₀ i.2 w J.active.layout.q ≃ Region H₁ i'.2 w J'.active.layout.q :=
  p.band.clean.reindex p.height (congrArg (fun u => number u w) p.parity)

theorem labels_val (x : Region H₀ i.2 w J.active.layout.q) :
    (p.labels x).val = (p.band.clean.localEquiv x).val :=
  p.band.clean.reindex_val p.height (congrArg (fun u => number u w) p.parity) x

theorem labels_ordinal (l : Fin (windowNames J H₀ x₀).length) :
    p.labels (windowIso J H₀ x₀ l) = windowIso J' H₁ x₁ (Fin.cast p.size l) :=
  p.band.clean.reindex_ordinal p.height (congrArg (fun u => number u w) p.parity) p.size l

theorem q (x : Region H₀ i.2 w J.active.layout.q) :
    J.active.layout.q x = J'.active.layout.q (p.labels x) := by
  rw [p.labels_val]
  exact p.band.clean.q_eq x

theorem both (x : Region H₀ i.2 w J.active.layout.q)
    (u : Core (Index m) d ⊕ Sparse.Slot (Fintype.card (Index m))) :
    D.both J.active u x = D'.both J'.active u (p.labels x) := by
  rw [p.labels_val]
  exact p.band.clean.signed_eq D D' p.band.fixed x u

theorem fresh (x : Region H₀ i.2 w J.active.layout.q)
    (u : Option (Sparse.FieldIndex n (Fintype.card (Index m)))) :
    D.fresh J.active j u x = D'.fresh J'.active j u (p.labels x) := by
  rw [p.labels_val]
  exact p.band.clean.fresh_eq D D' j.1 p.band.sheet x j.2 u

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

theorem fresh_eq (l : Fin (windowNames J H₀ x₀).length)
    (u : Option (Sparse.FieldIndex n (Fintype.card (Index m)))) :
    D.fresh J.active j u (windowIso J H₀ x₀ l) =
    D'.fresh J'.active j u (windowIso J' H₁ x₁ (Fin.cast p.size l)) := by
  rw [← p.labels_ordinal]
  exact p.fresh _ u

end SameStrip
end
end SFM.LiveProgress.Reset.Projection
