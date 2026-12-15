module

public import SFM.EpochCountsBank
public import SFM.EpochCountsBankMove

/-!
# Reusing all deterministic measurements of a stored row

The invariant concerns physical addresses and the selected tuple of
stored shifts. No future oracle values or subsequent masks appear.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity InformationCost FiniteMenu.Catalogue FiniteMenu.Parameters
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) (Index n) Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)} {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} (J : Projection W g) (J' : Projection Y g')
    (D : Design W.current E.slot n (mesh s)) (D' : Design Y.current E.slot n (mesh s))
    (ρ : Labels (Fin n) (Fin m)) (paid : List (Addr n)) (h : Large s n)
    (j : Design.Entries (Index m) E.SlotIndex n)
    (i : D.Groups j) (i' : D'.Groups j) (w : Rows (n^2))
    (a : D.Word j i) (a' : D'.Word j i')

local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "x₀" => number (Prod.snd i) w
local notation "x₁" => number (Prod.snd i') w

def BankPaid :=
  ∀ (hm : m ≤ n) (small : H₀ ≤ s.n ^ ((-1:ℝ)/3)) (z : Fin (repeats n))
    (v : Region H₀ i.2 w J.active.layout.q) (x : ((strips J D) j).Ticket i w)
    (r : Fin (D.phaseCount j i)),
    (((strips J D) j).baseRow i w
      (D.prepared J.active j i h.split_rate.choose_spec.1 (h.boost E.card))
      (Sparse.reference J.active.layout ((Fintype.card_fin _).le.trans (g.size_le.trans hm)))
      x r (a z) small).deposit (wire J H₀ x₀ v) (expand (compose ρ g.labels)) ⊆ paid.toFinset

namespace BankPaid
variable {J J' D D' ρ paid h j i i' w a a'}
    (P : BankPaid J D ρ paid h j i w a)
include P

theorem extend {l' : List (Addr n)} (hl : paid ⊆ l') :
    BankPaid J D ρ l' h j i w a := by
  intro hm small z v x r y hy
  exact List.mem_toFinset.mpr (hl (List.mem_toFinset.mp (P hm small z v x r hy)))

set_option maxHeartbeats 650000 in
theorem move (p : CommonStrip J J' D D' j i i' w) (e : ∀ t, (a t).val = (a' t).val) :
    BankPaid J' D' ρ paid h j i' w a' := by
  intro hm small' z v' y r'
  let x := Classical.choice (strip_ticket J D j i w)
  let v := p.labels.symm v'
  have small : H₀ ≤ s.n ^ ((-1:ℝ)/3) := p.height.le.trans small'
  have eq := p.base_match h.split_rate.choose_spec.1 (h.boost E.card)
    ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
    ((Fintype.card_fin _).le.trans (g'.size_le.trans hm))
    (A := strips J D) (B := strips J' D') (x := x) (y := y)
    (r := a z) (t := a z) (r' := r') (t' := a' z) small small' (e z)
  have he := eq.deposit_eq (wire J H₀ x₀ v) (wire J' H₁ x₁ v')
    (expand (compose ρ g.labels)) (expand (compose ρ g'.labels)) (p.address ρ v v')
  exact he.symm.subset.trans (P hm small z v x (a z))

end BankPaid

def bankRetainer (h : Large s n) : Retainer s n Ω where
  claim J D ρ l _ j i w a := BankPaid J D ρ l h j i w a
  extend P hl _ := BankPaid.extend P hl
  move P p e := BankPaid.move P p e

end
end SFM.LiveProgress.Reset.Projection
