module
public import SFM.SparseCanonTransfer
public import SFM.SparseRowWord
public import SFM.CenterUpdateSliceTickets
public import SFM.FiniteMenuGuard

/-! # Corresponding sparse rows give the same ordinal experiment -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.SameStrip
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Repair Repair.Port BaseField Sparse.Parity
open scoped Classical
noncomputable section
variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d b : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    {J : Projection W g} {J' : Projection Y g'}
    {k k' : E.SlotIndex} {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {j : Design.Entries (Index m) E.SlotIndex n} {i : D.Groups j} {i' : D'.Groups j}
    {w : Rows (n^2)} (p : SameStrip J J' D D' j i i' w)
    (S : Sparse.Subdivision s b)
    (hc : 2 * Boost.distortion (Fintype.card (Index m)) ≤ s.p 1)
    (hs : Fintype.card (Fin g.size) ≤ n) (hs' : Fintype.card (Fin g'.size) ≤ n)
    {A : D.Plans J.active} {B : D'.Plans J'.active}
    {x : (A j).Ticket i w} {y : (B j).Ticket i' w}
    (ht : ((A j).strips i w).get x = ((B j).strips i' w).get y)
    (h : InformationCost.Large s n) (hb : b = h.split_rate.choose) (hg : p.Guard h)
    {r t : Fin (D.phaseCount j i)} {r' t' : Fin (D'.phaseCount j i')}
    (hr : r.val = r'.val) (hu : t.val = t'.val)

local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "x₀" => number (Prod.snd i) w
local notation "x₁" => number (Prod.snd i') w

include p ht h hb hg hr hu
set_option maxHeartbeats 900000 in
theorem same_design :
    ((A j).ordinal i w (D.prepared J.active j i S hc) (Sparse.reference J.active.layout hs)
      x r t).Same
      ((B j).ordinal i' w (D'.prepared J'.active j i' S hc)
        (Sparse.reference J'.active.layout hs') y r' t') p.size := by
  subst b
  have ha : Sparse.origin (n^2) H₀ = Sparse.origin (n^2) H₁ :=
    congrArg (Sparse.origin (n^2)) p.height
  have hu' : H₀ / h.split_rate.choose = H₁ / h.split_rate.choose :=
    congrArg (· / (h.split_rate.choose:ℝ)) p.height
  refine Sparse.Board.Prepared.canon_same ha hu' p.height hr hu ?_ hg
  intro l
  refine ⟨p.q_eq l,p.fresh_eq l,p.stored_eq l,?_⟩
  exact p.mask (A := A) (B := B) x y ht l

end
end SFM.LiveProgress.Reset.Projection.SameStrip
