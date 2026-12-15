module

public import SFM.LiveProgressStripAddress

/-! # Reading the same ticket on a smaller retained support. -/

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

include p hsub

theorem rowBudget_eq (o) (ho : o ∈ X'.μ.support) :
    D.rowBudget J.active X.U.frame j i w o = D'.rowBudget J'.active X'.U.frame j i' w o := by
  unfold Design.rowBudget Sparse.oracle
  rw [X.table_eq o (hsub ho), X'.table_eq o ho]
  exact p.budget_eq ρ (f o)

include hs in
theorem bills_eq (o) (ho : o ∈ X'.μ.support) :
    D.bills J.active X.U.frame A j i w o = D'.bills J'.active X'.U.frame B j i' w o := by
  unfold Design.bills Sparse.oracle
  rw [X.table_eq o (hsub ho), X'.table_eq o ho]
  exact p.bill_eq ρ (f o) (A := A) (B := B) hs

include hs in
theorem nonzero (hne : ¬∀ o ∈ X'.μ.support, D'.bills J'.active X'.U.frame B j i' w o = 0) :
    ¬∀ o ∈ X.μ.support, D.bills J.active X.U.frame A j i w o = 0 := by
  intro hall
  exact hne fun o ho => (p.bills_eq ρ (A := A) (B := B) hs X X' hsub o ho).symm.trans
    (hall o (hsub ho))

include hs ht in
theorem acceptance (o) (ho : o ∈ X'.μ.support) :
    (A j).acceptable i w (Sparse.oracle X.U.frame o) x ↔
      (B j).acceptable i' w (Sparse.oracle X'.U.frame o) y := by
  unfold Sparse.oracle
  rw [X.table_eq o (hsub ho), X'.table_eq o ho]
  exact p.acceptable_eq ρ (f o) (A := A) (B := B) hs (x := x) (y := y) ht

include hs ht in
theorem probability (o) (ho : o ∈ X'.μ.support) :
    (A j).probability i w (Sparse.oracle X.U.frame o) x =
      (B j).probability i' w (Sparse.oracle X'.U.frame o) y := by
  unfold Sparse.oracle
  rw [X.table_eq o (hsub ho), X'.table_eq o ho]
  exact p.probability_eq ρ (f o) (A := A) (B := B) hs (x := x) (y := y) ht

end SameStrip
end
end SFM.LiveProgress.Reset.Projection
