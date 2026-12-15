module
public import SFM.SparseCanonWire

/-! # Transport of installed pilots and scores for matching tickets -/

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
    (h : InformationCost.Large s n) (hb : b = h.split_rate.choose) (hnames : p.Guard h)
    {r t : Fin (D.phaseCount j i)} {r' t' : Fin (D'.phaseCount j i')}
    (hr : r.val = r'.val) (hu : t.val = t'.val)


variable (v : BaseField.Windows.Region (D.height j i) (number i.2 w) J.active.layout.q)
  (v' : BaseField.Windows.Region (D'.height j i') (number i'.2 w) J'.active.layout.q)

include p ht h hb hnames hr hu

set_option maxHeartbeats 400000 in
theorem score_eq
    {f : Finset (Fin g.size) → ℝ} {f' : Finset (Fin g'.size) → ℝ}
    {τ : Instruction (Fin g.size) J.active.Index → ℝ}
    {τ' : Instruction (Fin g'.size) J'.active.Index → ℝ}
    (hg : HEq (normalized (cables J (D.height j i) (number i.2 w) v) f) (normalized (cables J' (D'.height j i') (number i'.2 w) v') f'))
    (hp : HEq (phases (cables J (D.height j i) (number i.2 w) v) τ) (phases (cables J' (D'.height j i') (number i'.2 w) v') τ')) :
    (A j).score i w (D.prepared J.active j i S hc) (Sparse.reference J.active.layout hs)
      b τ f (x,r) t =
    (B j).score i' w (D'.prepared J'.active j i' S hc) (Sparse.reference J'.active.layout hs')
      b τ' f' (y,r') t' := by
  have he := p.same_design S hc hs hs' (A:=A) (B:=B) (x:=x) (y:=y) (r:=r) (t:=t) (r':=r') (t':=t') ht h hb hnames hr hu
  have hm := he.costs hg hp
  exact ((A j).ordinal_score i w (D.prepared J.active j i S hc) (Sparse.reference J.active.layout hs)
    x r t v b τ f).trans ((congrArg₂ (· + ·) hm.1 (congrArg (· / (b:ℝ)^2) hm.2)).trans
      ((B j).ordinal_score i' w (D'.prepared J'.active j i' S hc)
        (Sparse.reference J'.active.layout hs') y r' t' v' b τ' f').symm)

end
end SFM.LiveProgress.Reset.Projection.SameStrip
