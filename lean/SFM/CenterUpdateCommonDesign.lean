module
public import SFM.SparseCutsCommon
public import SFM.SparseRowWord
public import SFM.CenterUpdateCommonAddress
public import SFM.BaseFieldCommonBoard

/-! # Unchanged old phases have the same common comparison design -/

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
    {r t : Fin (D.phaseCount j i)} {r' t' : Fin (D'.phaseCount j i')}
    (hu : t.val = t'.val)

local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'

include p hu
set_option maxHeartbeats 900000 in
theorem common_design (hf : H₀ ≤ s.n ^ ((-1:ℝ)/3)) (hf' : H₁ ≤ s.n ^ ((-1:ℝ)/3)) :
    ((A j).baseRow i w (D.prepared J.active j i S hc) (Sparse.reference J.active.layout hs)
      x r t hf).Same
      ((B j).baseRow i' w (D'.prepared J'.active j i' S hc)
        (Sparse.reference J'.active.layout hs') y r' t' hf') p.size := by
  have ha : Sparse.origin (n^2) H₀ = Sparse.origin (n^2) H₁ :=
    congrArg (Sparse.origin (n^2)) p.height
  have hu' : H₀ / b = H₁ / b := congrArg (· / (b:ℝ)) p.height
  refine Sparse.Board.Prepared.common_same ha hu' p.height hu hf hf' ?_
  intro l
  exact ⟨p.q_eq l,p.stored_eq l⟩

end
end SFM.LiveProgress.Reset.Projection.CommonStrip

