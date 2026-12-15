module

public import SFM.LiveProgressStripScore
public import SFM.SparseCanonActs

/-!
# Replaying a sparse choice against a new pool of calibrated anchors
-/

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

private theorem get_ticket {a b : List (ℝ × ℝ)} (h : a = b) (z : Fin a.length) :
    ∃ y : Fin b.length, a.get z = b.get y := by
  subst b
  exact ⟨z,rfl⟩

include p hs hsub h hsize hg hp

set_option maxHeartbeats 650000 in
theorem choice
    {a : Word (windowNames J H₀ x₀).length} {a' : Word (windowNames J' H₁ x₁).length}
    {pool : List (Instruction (Fin g'.size) J'.active.Index)}
    (he : castWord p.size a = a')
    (ha : D.CellChoice J.active X.U.frame A S hc hz τ j i w
      (anchors (cables J H₀ x₀ v) a))
    (hb : anchors (cables J' H₁ x₁ v') a' ⊆ pool) :
    D'.CellChoice J'.active X'.U.frame B S hc hz' τ' j i' w pool := by
  obtain ⟨x,r,t,acts,ok⟩ := ha
  obtain ⟨y,hy⟩ := get_ticket hs x
  let r' := Fin.cast p.phaseCount r
  let t' := Fin.cast p.phaseCount t
  refine ⟨y,r',t',?_,?_⟩
  · intro hn
    exact p.acts_sub S hc hz hz' (A := A) (B := B) (x := x) (y := y) hy h hsize hg
      (r := r) (t := t) (r' := r') (t' := t') rfl rfl v v' he
      (acts (p.nonzero ρ (A := A) (B := B) hs X X' hsub hn)) hb
  intro o ho
  obtain ⟨hx,good⟩ := ok o (hsub ho)
  refine ⟨(p.acceptance ρ (A := A) (B := B) hs X X' hsub (x := x) (y := y) hy o ho).mp hx,?_⟩
  intro hn
  have eq := p.offer_eq ρ (A := A) (B := B) hs X X' hsub (x := x) (y := y) hy
    S hc hz hz' h hsize hg v v' (τ := τ) (τ' := τ') hp
    (r := r) (t := t) (r' := r') (t' := t') rfl rfl o ho
  exact eq.symm.le.trans ((good (p.nonzero ρ (A := A) (B := B) hs X X' hsub hn)).trans
    (congrArg (_ * ·) (p.rowBudget_eq ρ X X' hsub o ho)).le)

end SameStrip
end
end SFM.LiveProgress.Reset.Projection
