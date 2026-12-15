module
public import SFM.SparseRefinement
public import SFM.SparseBoardSeparation
public import SFM.LiveProgressRecorded
import Mathlib.Tactic.Positivity

/-!
# The signed board at an actual live design

The stored list is the common coordinate list. The fresh list contains
the zero field and only the support currently being processed. The same
slot and phase stock serves every ticket of the chosen group.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset BaseField CenterUpdate Sparse.Parity Repair
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (j : Entries V κ n) (i : R.Groups j)

omit [DecidableEq V] in
theorem half_slope (V : Type) [Fintype V] (d : ℕ) : 2 * slope V d ≤ 1 := by
  have hp : 1 ≤ (Fintype.card (Core V d) : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hc : 0 < (Fintype.card (Core V d) : ℝ) := zero_lt_one.trans_le hp
  rw [slope,Sparse.beta,← one_div,← mul_div_assoc,div_le_iff₀ (by norm_num),
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [one_le_pow₀ hp (n := 3)]

def stripTicks := Sparse.quarter (R.sheets.depth j.1 + j.2.1) i.1

def phaseCount := 4 * R.stripTicks j i * Sparse.refinement d

theorem sparseBands :
    Bands P.layout.q
      (Sparse.angles (slope V d) (fraction V n) (Dyadic.unit d)
        (R.sheets.depth j.1) (R.sheets.data j.1) j.2 (lift P) i.1)
      (n^2) (R.stripTicks j i) (R.height j i) (Dyadic.unit d) :=
  ((R.sheets.valid j.1).deck (lift := lift P) (q := P.layout.q)
    (fun x => ⟨H.q_range (P.mark x),Reset.aligned P R.mesh x⟩) j.2).bands _ i.1.isLt

theorem height_bound : R.height j i ≤ 8 := by
  have h := (R.sheets.valid j.1).grid
  exact (h.period_le (j := j.2.1) (half_slope V d) i.1.isLt).trans h.span.rate

include P in
theorem phase_bound : R.phaseCount j i ≤ 8*n^5 :=
  Sparse.phase_stock R.tick R.size (Sparse.Bands.phase_limit (R.sparseBands P j i)
    ((R.sheets.valid j.1).grid.tick.cover_size R.size) (R.height_bound j i))

theorem board (S : Sparse.Subdivision s A) :
    Sparse.Board (R.phaseCount j i) (24*n^2*A) (Sparse.origin (n^2) (R.height j i))
      (meshSize d / A) (R.height j i / A) P.layout.q (R.fresh P j) (R.both P) := by
  rw [← Sparse.refinement_tick]
  exact (R.sheets.valid j.1).board (lift P) S.positive (Sparse.refinement_pos _)
    (R.sparseBands P j i) (fun a x => ⟨(R.bounded P a x).trans (by norm_num),
      by rw [Sparse.refinement_tick]; exact R.aligned P a x⟩)

end
end SFM.LiveProgress.Reset.Design
