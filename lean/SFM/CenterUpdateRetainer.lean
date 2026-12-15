module

public import SFM.PriorCommonRecord
public import SFM.CenterUpdateCommonAddress
public import SFM.SparseCutsTransfer
public import SFM.SparseCanonWire
public import SFM.SparsePatchRow

/-!
# Receipts for persistent sparse shifts

A stored shift is retained only on the fine rows on which the stored
coordinates furnish a full comparison experiment. The current support,
fresh shift and candidate ticket may all change during replay.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity InformationCost FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) (Index n) Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)} {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} (J : Projection W g) (J' : Projection Y g')
    (D : Design W.current E.slot n (mesh s)) (D' : Design Y.current E.slot n (mesh s))
    (f : Ω → Addr n → ℝ) (ρ : Labels (Fin n) (Fin m))
    (paid : List (Addr n)) (rows : Finset Ω) (h : Large s n)
    (j : Design.Entries (Index m) E.SlotIndex n)
    (i : D.Groups j) (i' : D'.Groups j) (w : Rows (n^2))
    (a : D.Word j i) (a' : D'.Word j i')



open Repair.Port FiniteMenu.Parameters

local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "x₀" => number (Prod.snd i) w
local notation "x₁" => number (Prod.snd i') w

def CommonPaid :=
  ∀ (hm : m ≤ n) (small : H₀ ≤ s.n ^ ((-1:ℝ)/3)) (z : Fin (repeats n))
    (v : Region H₀ i.2 w J.active.layout.q) (x : ((strips J D) j).Ticket i w)
    (r : Fin (D.phaseCount j i)),
    Design.Funded J.active f (compose ρ g.labels) paid rows
      (SameStrip.anchors (wire J H₀ x₀ v)
        (((strips J D) j).baseRow i w
          (D.prepared J.active j i h.split_rate.choose_spec.1 (h.boost E.card))
          (Sparse.reference J.active.layout ((Fintype.card_fin _).le.trans (g.size_le.trans hm)))
          x r (a z) small).design.acts)

theorem strip_ticket : Nonempty (((strips J D) j).Ticket i w) := by
  let P := (strips J D) j
  have hp := (P.deck.bands _ i.1.isLt).positive
  have hn : (univ : Finset (P.Ticket i w)).Nonempty :=
    nonempty_of_sum_ne_zero (P.size_sum i w |>.trans_ne hp.ne')
  exact hn.to_subtype.map Subtype.val

namespace CommonPaid
variable {J J' D D' f ρ paid rows h j i i' w a a'}
    (P : CommonPaid J D f ρ paid rows h j i w a)

include P
theorem extend {l' : List (Addr n)} {q' : Finset Ω} (hl : paid ⊆ l') (hq : q' ⊆ rows) :
    CommonPaid J D f ρ l' q' h j i w a := by
  intro hm small z v x r
  exact (P hm small z v x r).restrict (List.Subset.refl _) hl hq

set_option maxHeartbeats 650000 in
theorem move (p : CommonStrip J J' D D' j i i' w) (e : ∀ t, (a t).val = (a' t).val) :
    CommonPaid J' D' f ρ paid rows h j i' w a' := by
  intro hm small' z v' y r'
  let x := Classical.choice (strip_ticket J D j i w)
  let v := p.labels.symm v'
  have small : H₀ ≤ s.n ^ ((-1:ℝ)/3) := p.height.le.trans small'
  have eq := p.base_acts h.split_rate.choose_spec.1 (h.boost E.card)
    ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
    ((Fintype.card_fin _).le.trans (g'.size_le.trans hm))
    (A := strips J D) (B := strips J' D') (x := x) (y := y)
    (r := a z) (t := a z) (r' := r') (t' := a' z) small small' (e z)
  exact transfer_word (wire J H₀ x₀ v) (wire J' H₁ x₁ v') _ _ p.size eq
    (p.address ρ v v') (List.Subset.refl _) (List.Subset.refl _)
    (Finset.Subset.refl _) (P hm small z v x (a z))

end CommonPaid

def commonRetainer (f : Ω → Addr n → ℝ) (h : Large s n) : Retainer s n Ω where
  claim J D ρ l q j i w a := CommonPaid J D f ρ l q h j i w a
  extend P hl hq := CommonPaid.extend P hl hq
  move P p e := CommonPaid.move P p e

end
end SFM.LiveProgress.Reset.Projection

