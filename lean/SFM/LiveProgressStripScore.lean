module

public import SFM.LiveProgressStripRows
public import SFM.SparseCanonScores

/-! # Scores and probabilities on renamed tickets. -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    {J : Projection W g} {J' : Projection Y g'}
    {d : ℕ} {k k' : E.SlotIndex}
    {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {j : Design.Entries (Index m) E.SlotIndex n}
    {i : D.Groups j} {i' : D'.Groups j} {w : Rows (n^2)}
    (p : SameStrip J J' D D' j i i' w)
    (ρ : Labels (Fin n) (Fin m))

local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "q₀" => J.active.layout.q
local notation "q₁" => J'.active.layout.q
local notation "x₀" => number (Prod.snd i) w
local notation "x₁" => number (Prod.snd i') w
open Repair Repair.Port BaseField FiniteMenu.Catalogue InternalPrice

namespace SameStrip

variable {M : FiniteMenu.Global n} {f : Ω → Addr n → ℝ}
  {paid : List (Addr n)} {rows : Finset Ω}
  {A : D.Plans J.active} {B : D'.Plans J'.active}
  (hs : (A j).strips i w = (B j).strips i' w)
  (X : Design.Inspection (k := k) J.active M f (compose ρ g.labels) paid rows)
  (X' : Design.Inspection (k := k') J'.active M f (compose ρ g'.labels) paid rows)
  (hsub : X'.μ.support ⊆ X.μ.support)
  {x : (A j).Ticket i w} {y : (B j).Ticket i' w}
  (ht : ((A j).strips i w).get x = ((B j).strips i' w).get y)

variable {b : ℕ} (S : Sparse.Subdivision s b)
    (hc : 2 * Boost.distortion (Fintype.card (Index m)) ≤ s.p 1)
    (hz : Fintype.card (Fin g.size) ≤ n) (hz' : Fintype.card (Fin g'.size) ≤ n)
    (h : InformationCost.Large s n) (hsize : b = h.split_rate.choose) (hg : p.Guard h)
    (v : BaseField.Windows.Region (D.height j i) (number i.2 w) J.active.layout.q)
    (v' : BaseField.Windows.Region (D'.height j i') (number i'.2 w) J'.active.layout.q)
    {τ : Instruction (Fin g.size) J.active.Index → ℝ}
    {τ' : Instruction (Fin g'.size) J'.active.Index → ℝ}
    (hp : HEq (phases (cables J (D.height j i) (number i.2 w) v) τ)
      (phases (cables J' (D'.height j i') (number i'.2 w) v') τ'))

include p hs ht hsub h hsize hg hp

set_option maxHeartbeats 700000 in
theorem offer_eq
    {r t : Fin (D.phaseCount j i)} {r' t' : Fin (D'.phaseCount j i')}
    (hr : r.val = r'.val) (hu : t.val = t'.val)
    (o) (ho : o ∈ X'.μ.support) :
    (A j).offer i w (D.prepared J.active j i S hc) (Sparse.reference J.active.layout hz)
      b τ (X.U.frame.V o).f (x,r) t =
    (B j).offer i' w (D'.prepared J'.active j i' S hc) (Sparse.reference J'.active.layout hz')
      b τ' (X'.U.frame.V o).f (y,r') t' := by
  refine congrArg₂ (· * ·)
    (p.probability ρ (A := A) (B := B) hs X X' hsub (x := x) (y := y) ht o ho) ?_
  refine p.score_eq S hc hz hz' (A := A) (B := B) (x := x) (y := y) ht h hsize hg
    (r := r) (t := t) (r' := r') (t' := t') hr hu v v' ?_ hp
  rw [X.table_eq o (hsub ho),X'.table_eq o ho]
  exact (cables J H₀ x₀ v).table_heq (cables J' H₁ x₁ v') p.size (p.address ρ v v') (f o)

end SameStrip
end
end SFM.LiveProgress.Reset.Projection
