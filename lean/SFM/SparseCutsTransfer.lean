module
public import SFM.SparseCutsStable

/-!
# Transferring the ordinal common word across a changed sparse support
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.CommonStrip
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
    {w : Rows (n^2)} (p : CommonStrip J J' D D' j i i' w)
    (S : Sparse.Subdivision s b)
    (hc : 2 * Boost.distortion (Fintype.card (Index m)) ≤ s.p 1)
    (hs : Fintype.card (Fin g.size) ≤ n) (hs' : Fintype.card (Fin g'.size) ≤ n)
    {A : D.Plans J.active} {B : D'.Plans J'.active}
    {x : (A j).Ticket i w} {y : (B j).Ticket i' w}
    (hsmall : D.height j i ≤ s.n ^ ((-1:ℝ)/3))
    (hsmall' : D'.height j i' ≤ s.n ^ ((-1:ℝ)/3))
    {r t : Fin (D.phaseCount j i)} {r' t' : Fin (D'.phaseCount j i')}
    (hu : t.val = t'.val)


include p hu

set_option maxHeartbeats 450000 in
theorem base_match :
    ((A j).baseRow i w (D.prepared J.active j i S hc) (Sparse.reference J.active.layout hs)
      x r t hsmall).Same
      ((B j).baseRow i' w (D'.prepared J'.active j i' S hc)
        (Sparse.reference J'.active.layout hs') y r' t' hsmall') p.size := by
  refine Sparse.Board.Prepared.stored_match (congrArg (Sparse.origin (n^2)) p.height)
    (congrArg (· / (b:ℝ)) p.height) p.height hsmall hsmall' hu ?_
  exact fun l => ⟨p.q_eq l,p.stored_eq l⟩

set_option maxHeartbeats 450000 in
theorem base_acts :
    castWord p.size ((A j).baseRow i w (D.prepared J.active j i S hc)
      (Sparse.reference J.active.layout hs) x r t hsmall).design.acts =
      ((B j).baseRow i' w (D'.prepared J'.active j i' S hc)
        (Sparse.reference J'.active.layout hs') y r' t' hsmall').design.acts :=
  (p.base_match S hc hs hs' (A:=A) (B:=B) (x:=x) (y:=y) (r:=r) (t:=t) (r':=r') (t':=t')
    hsmall hsmall' hu).acts

end
end SFM.LiveProgress.Reset.Projection.CommonStrip
