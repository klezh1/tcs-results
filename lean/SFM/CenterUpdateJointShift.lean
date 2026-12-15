module

public import SFM.CenterUpdateRetainerActs
public import SFM.EpochCountsRetain
public import SFM.InternalPriceCommonInvoice
public import SFM.PriorCommonBook

/-!
# Joint retention of comparison phases and deterministic addresses

Every designated pilot has both receipts for the very same stored
phase. The deterministic list need only be paid on its physical
addresses, while the comparison schedule is calibrated over all rows.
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



open FiniteMenu.Parameters

def jointShift (f : Ω → Addr n → ℝ) (h : Large s n) :=
  Retainer.joint (commonRetainer f h) (bankRetainer h)

variable {J D f ρ paid rows h j i w a}
    (hm : m ≤ n) (x : D.Samples J.active (strips J D)) (old : D.Phases)
    {full : D.FreshRows}

local notation "P₀" => Projection.active J
local notation "Y₀" => strips J D
local notation "S₀" => And.left h.split_rate.choose_spec
local notation "V₀" => h.boost E.card
local notation "A₀" => le_trans (le_of_eq (Fintype.card_fin g.size)) (le_trans g.size_le hm)
local notation "ρ₀" => compose ρ g.labels

set_option maxHeartbeats 600000 in
theorem joint_funded
    (P : (jointShift f h).claim J D ρ paid rows j i w (old j i w)) :
    (∀ r z small, Design.Funded J.active f (compose ρ g.labels) paid rows
      (D.commonActs J.active Y₀ S₀ V₀ A₀ x old j i w r z small)) ∧
    ∀ r z, D.fixedBank J.active Y₀ S₀ V₀ A₀ x old (expand ρ₀) j i w r z ⊆ paid.toFinset := by
  refine ⟨?_,?_⟩
  · intro r z small
    exact common_funded hm x old r z small (a := old j i w) P.1 rfl
  · intro r z
    exact bank_funded hm x old r z (a := old j i w) (rows := rows) P.2 rfl

set_option maxHeartbeats 700000 in
theorem joint_paid (fresh : full j i w)
    (hp : Design.Funded J.active f (compose ρ g.labels) paid rows
      (D.commonPool J.active Y₀ S₀ V₀ A₀ x old full))
    (hb : D.readList full (D.fixedBank J.active Y₀ S₀ V₀ A₀ x old (expand ρ₀)) ⊆ paid) :
    (jointShift f h).claim J D ρ paid rows j i w (old j i w) := by
  constructor
  · intro k small z v tick t
    have hc : (commonRetainer f h).claim J D ρ paid rows j i w (old j i w) :=
      common_paid hm x old z (fun _ => rfl) fun t sm =>
        D.commonActs_funded J.active Y₀ S₀ V₀ A₀ x old j i w fresh hp z t sm
    exact hc k small z v tick t
  · intro k small z v tick t
    have hc : (bankRetainer h).claim J D ρ paid rows j i w (old j i w) := by
      apply bank_paid hm x old z (fun _ => rfl)
      intro t y hy
      exact List.mem_toFinset.mpr (hb (List.mem_toFinset.mp (D.readList_mem full
        (D.fixedBank J.active Y₀ S₀ V₀ A₀ x old (expand ρ₀)) j i w fresh z t hy)))
    exact hc k small z v tick t

end
end SFM.LiveProgress.Reset.Projection

