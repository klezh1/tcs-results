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
    (h : InformationCost.Large s n) (hb : b = h.split_rate.choose) (hg : p.Guard h)
    {r t : Fin (D.phaseCount j i)} {r' t' : Fin (D'.phaseCount j i')}
    (hr : r.val = r'.val) (hu : t.val = t'.val)


variable (v : BaseField.Windows.Region (D.height j i) (number i.2 w) J.active.layout.q)
  (v' : BaseField.Windows.Region (D'.height j i') (number i'.2 w) J'.active.layout.q)

include p ht h hb hg hr hu

set_option maxHeartbeats 400000 in
theorem acts_sub {a : Word (windowNames J (D.height j i) (number i.2 w)).length}
    {a' : Word (windowNames J' (D'.height j i') (number i'.2 w)).length} {pool : List (Instruction (Fin g'.size) J'.active.Index)}
    (he : castWord p.size a = a')
    (ha : ((A j).program i w (D.prepared J.active j i S hc)
      (Sparse.reference J.active.layout hs) x r t).T.acts ⊆
        anchors (cables J (D.height j i) (number i.2 w) v) a)
    (hp : anchors (cables J' (D'.height j i') (number i'.2 w) v') a' ⊆ pool) :
    ((B j).program i' w (D'.prepared J'.active j i' S hc)
      (Sparse.reference J'.active.layout hs') y r' t').T.acts ⊆ pool := by
  have h := (p.same_design S hc hs hs' (A:=A) (B:=B) (x:=x) (y:=y) (r:=r) (t:=t) (r':=r') (t':=t') ht h hb hg hr hu).acts
  have h₀ := (A j).ordinal_acts i w (D.prepared J.active j i S hc)
    (Sparse.reference J.active.layout hs) x r t v
  have h₁ := (B j).ordinal_acts i' w (D'.prepared J'.active j i' S hc)
    (Sparse.reference J'.active.layout hs') y r' t' v'
  exact List.Subset.trans (sub_of_eq h₁)
    ((cables J (D.height j i) (number i.2 w) v).push_subset (cables J' (D'.height j i') (number i'.2 w) v') p.size
      (wire_injective J _ _ v) h he (List.Subset.trans (sub_of_eq h₀.symm) ha) hp)

end
end SFM.LiveProgress.Reset.Projection.SameStrip
