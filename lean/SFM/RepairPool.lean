module

public import SFM.RepairLimits

/-!
# Uniformly budgeting the measured price channel

A single polylogarithmic budget pays for all sampled phases. None of
the bounds depend on the count, positions or widths of the actual bins.
-/

@[expose] public section
namespace SFM.Repair.Limits

open Finset InformationCost PriceTransport MeasuredSample
open Repair.Phases.Scores
open _root_.SFM.Repair.Limits.Bound
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n N k G C R : ℕ} {α Z : Type} [Fintype α] [Fintype Z]

theorem signs (hz : Fintype.card Z ≤ overhead n ^ 32) :
    Bound n (Fintype.card (Signs Z)+1) 35 := by
  have he := (((two n).mul (show Bound n (Fintype.card Z) 32 from hz)).add (one n)).add (one n)
  simp only [Signs,Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
  exact he.up (by decide)

theorem reader (hz : Fintype.card Z ≤ overhead n ^ 32) :
    Bound n (readerBudget Z) 34 :=
  (((show Bound n (Fintype.card Z) 32 from hz).mul (eight n)).add (two n)).up (by decide)

theorem rate (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hg : G ≤ overhead n ^ 64) :
    Bound n (Model.rate α Z G) 67 := by
  have h₁ : Bound n (MeasuredSample.Mesh.depth α) 1 := by
    apply first
    exact (Nat.le_succ _).trans (h.levels (by omega))
  have h₂ := ((Bound.four n).mul h₁).add (one n)
  have h₃ := (c n (x := 3) (by decide)).mul (reader hz)
  have h₄ := (two n).mul (show Bound n G 64 from hg)
  exact ((h₃.add h₂).add h₄).up (by decide)

theorem reserve (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hg : G ≤ overhead n ^ 64)
    (hn : N ≤ overhead n ^ 2) (hr : R ≤ overhead n ^ 64) (hc : C ≤ overhead n) :
    Model.reserve α Z N G R C ≤ overhead n ^ 256 := by
  have h₁ := (show Bound n R 64 from hr).add (one n)
  have h₂ := (show Bound n N 2 from hn).add (one n)
  have h₃ := (first hc).add (Bound.four n)
  exact (((((h₁.mul h₂).mul (signs hz)).mul h₃).mul (rate h ha hz hg))).le (by decide)

theorem pooled (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hg : G ≤ overhead n ^ 64)
    (hn : N ≤ overhead n ^ 2) (hr : R ≤ overhead n ^ 64) (hc : C ≤ overhead n) :
    Model.reserve α Z N G R C ≤ pool n :=
  (reserve h ha hz hg hn hr hc).trans (pool_covers n (by decide))

theorem per_phase (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hg : G ≤ overhead n ^ 64)
    (hn : N ≤ overhead n ^ 2) (hc : C ≤ overhead n) (m D : ℕ) :
    Model.perPhase α Z N m D C G ≤ (m*(D+1)+1) * overhead n ^ 256 := by
  have hr : 1 ≤ overhead n ^ 64 := Nat.one_le_pow _ _ (overhead_one n)
  have hh := Model.movement_allowance α Z m D N G 1 C
  rw [one_mul] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (reserve h ha hz hg hn hr hc))

theorem dyadic_depth (h : Large s n) (hd : Dyadic.Good s k) (hn : N ≤ k+8) :
    N ≤ overhead n ^ 2 := by
  have h₁ := h.dyadic_depth hd
  have h₂ := overhead_min n
  have h₃ := Nat.mul_le_mul_left (overhead n) (show 2 ≤ overhead n by omega)
  rw [sq]
  omega

theorem dyadic_budget {d : ℕ} (hn : N ≤ d+8) :
    Dyadic.unit d * (2^N : ℕ) ≤ 4 * (64 : ℕ) := by
  refine (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hn))
    (Dyadic.unit_pos d).le).trans ?_
  rw [pow_add,Nat.cast_mul,← mul_assoc,mul_comm (Dyadic.unit d)]
  change ((Dyadic.size d:ℝ) * Dyadic.unit d) * _ ≤ _
  rw [Dyadic.size_unit]
  norm_num

end
end SFM.Repair.Limits
