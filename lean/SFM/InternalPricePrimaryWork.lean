module

public import SFM.InternalPricePrimaryPositions
public import SFM.InternalPriceInstallPool

/-!
# The price per occupied position of a primary trial

All attempts in the same cell see exactly the same number of positions.
Only the keys, comparisons and the public pilot word depend on the trial.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Pilots
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost InternalPrice
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)}
  (B : R.PrimaryPilots P U) (hA : 0 < A) (i : R.CellSet P U → Fin M.letters)
  (hs : Fintype.card α ≤ n) (changed : R.CellSet P U → Prop)

variable (h : Large s n) (hm : Fintype.card V ≤ n+2) (hu : (A:ℝ) ≤ s.p 65)
    (a : R.CellSet P U) (j : Fin (Parameters.repeats n))

abbrev scene := R.primaryScene P a.val.1 (B.x a) hA ((B.trial a).word (i a) j)

theorem positions :
    (B.scene hA i a j).positions (block P.layout (width a.val.1) a.val.2) =
      (occupied a).card :=
  positions_eq P.layout _ _ _ (R.primary_center P a.val.1 (B.x a) hA ((B.trial a).word (i a) j))

theorem readiness : (B.scene hA i a j).Ready (B.acts hA i hs a j) :=
  (R.primary_built P a.val.1 (B.x a) hA ((B.trial a).word (i a) j) hs).ready

include h in
theorem passes (J : Instruction α P.Index) (hJ : J ∈ B.acts hA i hs a j) :
    (J.passes:ℝ) ≤ s.p 1 := by
  have hp : J.passes ≤ PriceTransport.passes n (Sparse.SceneScale.depth n) :=
    (((B.readiness hA i hs a j).1 J hJ).2)
  exact (Nat.cast_le.mpr hp).trans (h.reserve_price.passes
    (Nat.le_of_succ_le (h.depth_pool (show 5 ≤ 64 by decide))))

include h hm hu

theorem attempt_length :
    ((B.acts hA i hs a j).length:ℝ) ≤ s.p 136 * (occupied a).card := by
  have ht := R.primary_built P a.val.1 (B.x a) hA ((B.trial a).word (i a) j) hs
  have he := B.positions hA i a j
  rcases Nat.eq_zero_or_pos (occupied a).card with hz|hz
  · rw [acts,design,ht.empty (he.trans hz),hz,List.length_nil,Nat.cast_zero,mul_zero]
  rw [← he]
  have hp := ((B.scene hA i a j).positions_le _).trans
    (R.primary_segment P a.val.1 (B.x a) hA ((B.trial a).word (i a) j) hs).size
  exact (Nat.cast_le.mpr ht.length).trans (Install.per_window s (he.symm ▸ hz)
    (h.reserve_price.depth hp)
    (R.primary_keys P a.val.1 (B.x a) hA ((B.trial a).word (i a) j) h hm hu))

theorem attempt_cost :
    (Schedule.cost (B.acts hA i hs a j) n:ℝ) ≤ s.p 148 * (occupied a).card := by
  refine (Install.cost (B.passes hA i hs h a j) h.reserve_price.repetitions).trans ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (B.attempt_length hA i hs h hm hu a j) (s.nn _)).trans ?_
  rw [← mul_assoc,s.mul]
  exact le_rfl

theorem attempt_invoice :
    (Install.invoice (occupied a).card (B.scene hA i a j).keys.length:ℝ) ≤
      s.p 68 * (occupied a).card := by
  rw [mul_comm (s.p 68)]
  exact Install.invoice_price _
    (R.primary_keys P a.val.1 (B.x a) hA ((B.trial a).word (i a) j) h hm hu)

end
end SFM.LiveProgress.Reset.Design.Pilots
