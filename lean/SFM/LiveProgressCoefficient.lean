module
public import SFM.LiveProgressMeasure
public import SFM.SlabLocalReceipts
public import SFM.InformationCostLargeInteger
import Mathlib.Tactic.Ring

/-!
# A sparse strip charge is a single listed coefficient

The activation uses at most the dyadic exponent of the height in
half-ticks. Cancelling it keeps the original physical mesh denominator.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open CenterUpdate Sparse.Parity Repair
open scoped Classical
noncomputable section

private theorem listed_tick {n d u v : ℕ} {M : FiniteMenu.Global n}
    (hd : Dyadic.size d ≤ M.bound)
    (hu : 2 ^ Plan.cutoff (Sparse.quarter u v) ≤ M.bound) (a b : ℝ) :
    FiniteMenu.Listed M.numbers
      (2 * (4 * (Sparse.quarter u v : ℝ) * Dyadic.unit d) *
        BaseField.activation (Plan.cutoff (Sparse.quarter u v)) a b) := by
  let k := Plan.cutoff (Sparse.quarter u v)
  let l := BaseField.roundIndex k a b
  have hl : l ≤ k := BaseField.roundIndex_le _ _ _
  have hk : 2 ^ (k-l) ≤ M.bound :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k l)).trans hu
  have eq : (2:ℝ) ^ k = 8 * (Sparse.quarter u v : ℝ) := by
    rw [show k = u-(v+1)+3 from Plan.quarter_cutoff u v, Sparse.quarter, pow_add]
    push_cast
    ring
  refine ⟨_, M.fraction hk hd, ?_⟩
  push_cast
  rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hl,eq]
  change _ = 2 * (4 * (Sparse.quarter u v : ℝ) *
    (1 / (Dyadic.size d : ℝ))) * (1 / 2 ^ l)
  ring

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y) {M : FiniteMenu.Global n}

theorem coeff_listed (hM : M.Sized) (h : InformationCost.Large s n)
    (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) :
    FiniteMenu.Listed M.numbers (2 * R.height j i * (R.windows P A Y Q j i).prob w) := by
  change FiniteMenu.Listed M.numbers (2 * R.height j i * (Q j).prob i w)
  rw [Plan.Decision.prob]
  split
  · rw [mul_zero]
    exact M.listed_zero
  · have hh : R.height j i =
        4 * (Sparse.quarter (R.sheets.depth j.1+j.2.1) i.1 : ℝ) * Dyadic.unit d :=
      (((Y j).deck.bands _ i.1.isLt)).period
    have hn := h.hn
    rw [hh, Plan.probability]
    exact listed_tick (d := d)
      ((h.dyadic R.tick).trans (hM.finite_power (by decide) (by omega)))
      ((Plan.series_limit (R.sheets.limit j.1) j.2.1 i.1).trans
        (hM.receipt_depth (by omega))) _ _

end
end SFM.LiveProgress.Reset.Design

