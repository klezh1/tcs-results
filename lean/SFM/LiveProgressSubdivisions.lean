module

public import SFM.LiveProgressSize

/-!
# Subdivision counts for the sparse launch
-/

@[expose] public section
namespace SFM.InformationCost.Large
open LiveProgress LiveProgress.Reset Repair
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n d : ℕ} {V : Type} [Fintype V]
  (h : Large s n) (hm : Fintype.card V ≤ n+2) (hd : Dyadic.Good s d)
include h hm hd

theorem sparse_distortion :
    Sparse.distortion (Fintype.card V) (slope V d) ≤ (overhead n : ℝ)^20 := by
  rw [Sparse.distortion,div_eq_mul_inv,pow_succ']
  have hp : 0 ≤ (slope V d)⁻¹ := by unfold slope Sparse.beta; positivity
  refine mul_le_mul ?_ (h.inverse hm hd) hp (Nat.cast_nonneg (overhead n))
  linarith only [h.grid_cost hm,Nat.cast_nonneg (α := ℝ) (Sparse.levels (Fintype.card V))]

theorem tile :
    Sparse.tileFactor (Fintype.card V) (slope V d) (2 * Boost.distortion (Fintype.card V))
      ≤ (overhead n : ℝ)^20 := by
  refine max_le ?_ (h.sparse_distortion hm hd)
  rw [Boost.distortion]
  apply le_trans _ (le_self_pow₀ (overhead_real n) (show 20 ≠ (0 : ℕ) by decide))
  linarith only [h.grid_cost hm,Nat.cast_nonneg (α := ℝ) (Sparse.levels (Fintype.card V))]

theorem divisions_grid : 2 * Design.divisions V n d ≤ (overhead n : ℝ)^32 := by
  let c := Sparse.tileFactor (Fintype.card V) (slope V d) (2 * Boost.distortion (Fintype.card V))
  have hc : 0 ≤ c := (show 0 ≤ 2*(2*Boost.distortion (Fintype.card V)) by
    unfold Boost.distortion; positivity).trans (le_max_left _ _)
  have hb : (4096 : ℝ) ≤ (overhead n : ℝ) := by
    exact_mod_cast (show 4096 ≤ 2^20 by decide).trans (overhead_min n)
  calc
    _ = 4096 * (Design.gap V n * c) := by
      unfold Design.divisions Design.gap Sparse.divisions c
      ring
    _ ≤ (overhead n : ℝ) * ((overhead n : ℝ)^2 * (overhead n : ℝ)^20) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (h.gap hm) (h.tile hm hd) hc (by positivity))
        (show (0:ℝ) ≤ 4096 by norm_num) |>.trans
        (mul_le_mul_of_nonneg_right hb (by positivity))
    _ ≤ _ := by
      rw [← pow_add, ← pow_succ']
      exact pow_le_pow_right₀ (overhead_real n) (by decide)

theorem divisions : 2 * Design.divisions V n d ≤ s.p 1 :=
  (h.divisions_grid hm hd).trans (h.cost _ (by decide))

end
end SFM.InformationCost.Large
