module

public import SFM.EpochCountsRetainer

/-!
# From the fixed bank list to a retained row and back

Buying the prefixes for any single fresh ticket suffices to cover
every future ticket drawn with the same stored phase.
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

variable {J D ρ paid h j i w a} {rows : Finset Ω}
    (hm : m ≤ n) (x : D.Samples J.active (strips J D)) (old : D.Phases)
    (r z : Fin (repeats n))

set_option maxHeartbeats 550000 in
theorem bank_funded (P : (bankRetainer h).claim J D ρ paid rows j i w a)
    (eq : old j i w z = a z) : D.fixedBank J.active (strips J D) h.split_rate.choose_spec.1 (h.boost E.card)
      ((Fintype.card_fin _).le.trans (g.size_le.trans hm)) x old (expand (compose ρ g.labels)) j i w r z ⊆ paid.toFinset := by
  by_cases hs : H₀ ≤ s.n ^ ((-1:ℝ)/3)
  · by_cases hv : Nonempty (Region H₀ i.2 w J.active.layout.q)
    · rw [D.fixedBank_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hs (Classical.choice hv)]
      unfold Design.commonRow
      rw [eq]
      exact P hm hs z (Classical.choice hv) (x j i w r).1 (x j i w r).2
    rw [Design.fixedBank,dite_eq_left hs,dite_eq_right hv]
    exact empty_subset _
  rw [Design.fixedBank,dite_eq_right hs]
  exact empty_subset _

set_option maxHeartbeats 650000 in
theorem bank_paid (eq : ∀ z, old j i w z = a z)
    (P : ∀ z, D.fixedBank J.active (strips J D) h.split_rate.choose_spec.1 (h.boost E.card)
      ((Fintype.card_fin _).le.trans (g.size_le.trans hm)) x old (expand (compose ρ g.labels)) j i w r z ⊆ paid.toFinset) :
    (bankRetainer h).claim J D ρ paid rows j i w a := by
  intro _ sm t v y u
  have hp := P t
  rw [D.fixedBank_eq _ _ _ _ _ _ _ _ _ _ _ _ _ sm v] at hp
  let c := CommonStrip.refl J D j i w
  have he := c.base_match h.split_rate.choose_spec.1 (h.boost E.card)
    ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
    ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
    (A := strips J D) (B := strips J D) (x := (x j i w r).1) (y := y)
    (r := (x j i w r).2) (t := old j i w t)
    (r' := u) (t' := a t) sm sm (congrArg Fin.val (eq t))
  have he' := he.deposit_eq (wire J H₀ x₀ v) (wire J H₀ x₀ v)
    (expand (compose ρ g.labels)) (expand (compose ρ g.labels)) (c.address ρ v v)
  exact he'.symm.subset.trans hp

end
end SFM.LiveProgress.Reset.Projection
