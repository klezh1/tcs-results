module

public import SFM.FiniteMenuGuard

/-! # Persistent coarse guard signals under repeated reuse -/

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
    {i'' : D''.Groups j} {w : Rows (n^2)}

private theorem cast_refl {a : ℕ} (f : Fin a → ℝ) (h : a = a) (i : Fin a) :
    f i = f (Fin.cast h i) := rfl

private theorem cast_trans {a b c : ℕ} (f : Fin c → ℝ) (e : a = b) (e' : b = c)
    (h : a = c) (i : Fin a) :
    f (Fin.cast e' (Fin.cast e i)) = f (Fin.cast h i) := rfl

theorem guard_refl (h : Large s n) (J : Projection W g) (D : Design W.current k n d)
    (j : Design.Entries (Index m) E.SlotIndex n) (i : D.Groups j) (w : Rows (n^2)) :
    (SameStrip.refl J D j i w).Guard h := by
  intro l t
  exact cast_refl (fun a => signal J d h.split_rate.choose (D.height j i) (number i.2 w) a t)
    (SameStrip.refl J D j i w).size l

theorem guard_trans {p : SameStrip J J' D D' j i i' w}
    {p' : SameStrip J' J'' D' D'' j i' i'' w} {h : Large s n}
    (hp : p.Guard h) (hp' : p'.Guard h) : (p.trans p').Guard h := by
  intro l t
  exact (hp l t).trans ((hp' (Fin.cast p.size l) t).trans
    (cast_trans (fun a => signal J'' d h.split_rate.choose (D''.height j i'') (number i''.2 w) a t)
      p.size p'.size (p.trans p').size l))

end
end SFM.LiveProgress.Reset.Projection.SameStrip
