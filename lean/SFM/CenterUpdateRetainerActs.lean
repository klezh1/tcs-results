module

public import SFM.CenterUpdateRetainer
public import SFM.FiniteMenuLedgerSource

/-!
# Funding the common part of a physical comparison row

A single chosen ticket for a stored shift suffices. A different
ticket or a different fresh shift yields the same common anchors.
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

variable {J D f ρ paid rows h j i w a}
    (hm : m ≤ n) (x : D.Samples J.active (strips J D)) (old : D.Phases)
    (r z : Fin (repeats n)) (small : D.height j i ≤ s.n ^ ((-1:ℝ)/3))

local notation "H₀" => Design.height D j i
local notation "x₀" => number (Prod.snd i) w

set_option maxHeartbeats 550000 in
theorem common_funded
    (P : (commonRetainer f h).claim J D ρ paid rows j i w a)
    (eq : old j i w z = a z) :
    Design.Funded J.active f (compose ρ g.labels) paid rows
      (D.commonActs J.active (strips J D) h.split_rate.choose_spec.1 (h.boost E.card) ((Fintype.card_fin _).le.trans (g.size_le.trans hm)) x old j i w r z small) := by
  by_cases hv : Nonempty (Region H₀ i.2 w J.active.layout.q)
  · rw [D.commonActs_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (Classical.choice hv)]
    unfold Design.commonRow
    rw [eq]
    exact P hm small z (Classical.choice hv) (x j i w r).1 (x j i w r).2
  rw [Design.commonActs,dite_eq_right hv]
  exact Design.unfunded_empty _ _

set_option maxHeartbeats 600000 in
theorem common_paid
    (eq : ∀ z, old j i w z = a z)
    (P : ∀ (z : Fin (repeats n)) (small : H₀ ≤ s.n ^ ((-1:ℝ)/3)),
      Design.Funded J.active f (compose ρ g.labels) paid rows
        (D.commonActs J.active (strips J D) h.split_rate.choose_spec.1 (h.boost E.card) ((Fintype.card_fin _).le.trans (g.size_le.trans hm)) x old j i w r z small)) :
    (commonRetainer f h).claim J D ρ paid rows j i w a := by
  intro _ sm t v y u
  have H := P t sm
  rw [D.commonActs_eq _ _ _ _ _ _ _ _ _ _ _ _ _ v] at H
  have he := (CommonStrip.refl J D j i w).base_acts h.split_rate.choose_spec.1 (h.boost E.card) ((Fintype.card_fin _).le.trans (g.size_le.trans hm)) ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
    (A := strips J D) (B := strips J D)
    (x := (x j i w r).1) (y := y)
    (r := (x j i w r).2) (t := old j i w t)
    (r' := u) (t' := a t) sm sm (congrArg Fin.val (eq t))
  exact transfer_word (wire J H₀ x₀ v) (wire J H₀ x₀ v) _ _ (CommonStrip.refl J D j i w).size he
    ((CommonStrip.refl J D j i w).address ρ v v) (List.Subset.refl _)
    (List.Subset.refl _) (Finset.Subset.refl _) H

end
end SFM.LiveProgress.Reset.Projection
