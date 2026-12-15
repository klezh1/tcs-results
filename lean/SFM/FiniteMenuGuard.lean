module

public import SFM.CenterUpdateSliceStrip
public import SFM.LiveProgressGridSize
public import SFM.SparseBoard

/-!
# Safety coordinates in reusable sparse comparisons

The public names on coarse intervals can depend on the coding of
the whole alphabet. Their equality is recorded in addition to local
agreement. On the small intervals every name is just a fixed shift
of the center and the extra equality follows from local agreement.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.SameStrip
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity InformationCost
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' R'' T'' : E.Row}
    {Z Z' Z'' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {Y' : E.Watch R'' T'' Z''}
    {g g' g'' : Ground m} {J : Projection W g} {J' : Projection Y g'} {J'' : Projection Y' g''}
    {k k' k'' : E.SlotIndex} {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {D'' : Design Y'.current k'' n d}
    {j : Design.Entries (Index m) E.SlotIndex n} {i : D.Groups j} {i' : D'.Groups j}
    {i'' : D''.Groups j} {w : Rows (n^2)} (p : SameStrip J J' D D' j i i' w)
    (h : Large s n)

local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "x₀" => number (Prod.snd i) w
local notation "x₁" => number (Prod.snd i') w

abbrev Bit (n m : ℕ) := Option (Option (Sparse.FieldIndex n (Fintype.card (Index m))))

def signal (J : Projection W g) (d b : ℕ) (u : ℝ) (v : ℤ)
    (l : Fin (windowNames J u v).length) (t : Bit n m) :=
  Sparse.Board.names s u (24*n^2*b) (Sparse.origin (n^2) u) (meshSize d / b) (u / b)
    J.active.layout.q t (windowIso J u v l)

def Guard :=
  ∀ (l : Fin (windowNames J H₀ x₀).length) (t : Bit n m),
    signal J d h.split_rate.choose H₀ x₀ l t =
      signal J' d h.split_rate.choose H₁ x₁ (Fin.cast p.size l) t

end
end SFM.LiveProgress.Reset.Projection.SameStrip
