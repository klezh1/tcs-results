module

public import SFM.PriorFrozenCode
public import SFM.CenterUpdateCommonView
public import SFM.FiniteMenuSideBook

/-!
# Retained phases on windows with a mutable support

The probability certificate is required on every later presentation
of the same local table. The physical receipts are tracked separately
so that they refer to exactly the same tuple of shifts.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity InformationCost FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) (Index n) Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)} {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} (J : Projection W g) (J' : Projection Y g')
    (D : Design W.current E.slot n (mesh s)) (D' : Design Y.current E.slot n (mesh s))
    (f : Ω → Addr n → ℝ) (ρ : Labels (Fin n) (Fin m))
    (paid : List (Addr n)) (rows : Finset Ω) (h : Large s n)
    (j : Design.Entries (Index m) E.SlotIndex n)
    (i : D.Groups j) (i' : D'.Groups j) (w : Rows (n^2))
    (a : D.Word j i) (a' : D'.Word j i')


def SafePhase :=
  ∀ {R' T' : E.Row} {Z' : Finset (Index m)} {Y : E.Watch R' T' Z'} {g' : Ground m}
    (J' : Projection Y g') (D' : Design Y.current E.slot n (mesh s))
    (i' : D'.Groups j), CommonStrip J J' D D' j i i' w →
    ∀ a' : D'.Word j i', (∀ t, (a t).val = (a' t).val) →
    ∀ {β : Type} [LinearOrder β] {r : Fin g'.size ↪ β}
      (A : Frame J'.active.layout r (Design.scale J'.active E.slot) Ω) (o : Ω), o ∈ rows →
      (A.V o).f = table (compose ρ g'.labels) (f o) →
      D'.missed J'.active A j i' w h.split_rate.choose o a' = 0

namespace SafePhase
variable {J J' D D' f ρ rows h j i i' w a a'}
    (P : SafePhase J D f ρ rows h j i w a)
include P
theorem move (p : CommonStrip J J' D D' j i i' w) (e : ∀ t, (a t).val = (a' t).val) :
    SafePhase J' D' f ρ rows h j i' w a' := by
  intro _ _ _ _ _ J'' D'' i'' q a'' e'
  exact P J'' D'' i'' (p.trans q) a'' (fun t => (e t).trans (e' t))

theorem restrict {u : Finset Ω} (hu : u ⊆ rows) : SafePhase J D f ρ u h j i w a := by
  intro _ _ _ _ _ J' D' i' q a' e _ _ _ A o ho
  exact P J' D' i' q a' e A o (hu ho)

theorem now {β : Type} [LinearOrder β] {r : Fin g.size ↪ β}
    (A : Frame J.active.layout r (Design.scale J.active E.slot) Ω) (o : Ω) (ho : o ∈ rows)
    (he : (A.V o).f = table (compose ρ g.labels) (f o)) :
    D.missed J.active A j i w h.split_rate.choose o a = 0 :=
  P J D i (CommonStrip.refl J D j i w) a (fun _ => rfl) A o ho he

end SafePhase

/-- The stationary part of the sparse bill for one stored shift tuple. -/
structure Retainer (s : Budget.Scale) (n : ℕ) (Ω : Type) [Fintype Ω] where
  claim : ∀ {m} {E : Host.Epoch s n (Index m) (Index n) Ω} {R T : E.Row}
    {Z : Finset (Index m)} {W : E.Watch R T Z} {g : Ground m},
    Projection W g → (D : Design W.current E.slot n (mesh s)) →
    Labels (Fin n) (Fin m) → List (Addr n) → Finset Ω →
    (j : Design.Entries (Index m) E.SlotIndex n) → (i : D.Groups j) →
    Rows (n^2) → D.Word j i → Prop
  extend : ∀ {m} {E : Host.Epoch s n (Index m) (Index n) Ω} {R T : E.Row}
    {Z : Finset (Index m)} {W : E.Watch R T Z} {g : Ground m}
    {J : Projection W g} {D : Design W.current E.slot n (mesh s)}
    {ρ l q j i w a l' q'}, claim J D ρ l q j i w a → l ⊆ l' → q' ⊆ q → claim J D ρ l' q' j i w a
  move : ∀ {m} {E : Host.Epoch s n (Index m) (Index n) Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)} {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {D : Design W.current E.slot n (mesh s)} {D' : Design Y.current E.slot n (mesh s)}
    {ρ l q j i i' w a} {a' : D'.Word j i'}, claim J D ρ l q j i w a → CommonStrip J J' D D' j i i' w →
      (∀ t, (a t).val = (a' t).val) → claim J' D' ρ l q j i' w a'

end
end SFM.LiveProgress.Reset.Projection
