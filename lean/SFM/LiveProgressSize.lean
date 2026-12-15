module

public import SFM.InformationCostLargeBase
public import SFM.LiveProgressRecorded

/-!
# Joint room for the primary and sparse coordinates

One eventual bound on the logarithmic overhead suffices for the
lattice construction, the threshold mesh and the task subdivisions.
All estimates are uniform in the occupied slots.
-/

@[expose] public section
namespace SFM.InformationCost.Large
open LiveProgress LiveProgress.Reset Repair
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n d : ℕ} {V : Type} [Fintype V]
  (h : Large s n) (hm : Fintype.card V ≤ n+2) (hd : Dyadic.Good s d)
include h hm

theorem grid_cost : 2^20 * (Sparse.levels (Fintype.card V) : ℝ) ≤ (overhead n : ℝ) := by
  exact_mod_cast h.levels_scaled hm

theorem boost : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1 := by
  rw [Boost.distortion]
  linarith only [h.grid_cost hm,h.unit_cost,Nat.cast_nonneg (α := ℝ) (Sparse.levels (Fintype.card V))]

theorem gap : Design.gap V n ≤ (overhead n : ℝ)^2 := by
  unfold Design.gap Sparse.loss fraction Sparse.Grid.fraction
  rw [div_div_eq_mul_div,div_one]
  have hb : (2:ℝ)^20 ≤ (overhead n:ℝ) := by exact_mod_cast overhead_min n
  have hc : (Nat.clog 2 (n^2) : ℝ) + 1 ≤ (overhead n : ℝ) := by
    exact_mod_cast h.clog (show 2 ≤ 64 by decide)
  linarith only [h.grid_cost hm,hc,mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (α := ℝ) (overhead n)),Nat.cast_nonneg (α := ℝ) (overhead n)]

include hd

theorem inverse : (slope V d)⁻¹ ≤ (overhead n : ℝ)^19 := by
  rw [slope,Sparse.beta,inv_div,div_inv_eq_mul]
  have hb : (2048 : ℝ) ≤ (overhead n : ℝ) := by
    exact_mod_cast (show 2048 ≤ 2^20 by decide).trans (overhead_min n)
  have hc : (Fintype.card (Core V d) : ℝ) ≤ (overhead n : ℝ)^6 := by
    exact_mod_cast h.cardinal hm hd
  have ht := mul_le_mul hb (pow_le_pow_left₀ (by positivity) hc 3)
    (by positivity) (Nat.cast_nonneg (overhead n))
  rw [← pow_mul,← pow_succ',show 6 * 3 + 1 = 19 from rfl] at ht
  linarith only [ht]

theorem room : Room s V d := by
  refine ⟨?_,?_,?_⟩
  · linarith only [h.grid_cost hm,h.unit_cost,
      Nat.cast_nonneg (α := ℝ) (Sparse.levels (Fintype.card V))]
  · have hi := (h.inverse hm hd).trans (h.cost 19 (by decide))
    rw [slope,Sparse.beta,inv_div,div_inv_eq_mul] at hi
    linarith only [hi,s.nn 1]
  · exact le_trans (by exact_mod_cast h.slots hm :
      (Fintype.card (Sparse.Slot (Fintype.card V)) : ℝ) ≤ (overhead n : ℝ)^3)
      (h.cost 3 (by decide))

end
end SFM.InformationCost.Large
