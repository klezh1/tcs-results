module

public import SFM.LiveProgressSubdivisions
public import SFM.EpochCountsStockCost

/-!
# Geometric cost of sparse probes on the finite grid

The harmonic loss is quadratic in the padded logarithm. We bound it
by its fourth power to keep constants separate from subdivision sizes.
-/

@[expose] public section
namespace SFM.InformationCost.Large
open Finset Budget PermutationClock LiveProgress LiveProgress.Reset Repair
open scoped Classical
noncomputable section

variable {s : Scale} {n : ℕ} (h : Large s n)

include h in
theorem harmonic : groupFactor n 1 ≤ (overhead n : ℝ)^4 := by
  have ho : (2:ℝ)^20 ≤ overhead n := by exact_mod_cast overhead_min n
  have hl : (Nat.clog 2 (2*n) : ℝ) + 1 ≤ overhead n := by
    exact_mod_cast (Nat.le_mul_of_pos_left (Sparse.levels (2*n))
      (show 0 < 2^20 by decide))
  have hc : (Nat.clog 2 n : ℝ) + 1 ≤ overhead n := by
    exact_mod_cast h.levels (m := n) (by omega)
  have hs : (2:ℝ)^20 * overhead n ≤ (overhead n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ho (Nat.cast_nonneg _)
  rw [groupFactor,threshold,orderFor,Nat.cast_mul,Nat.cast_ofNat,
    show 4 = (2:ℕ)+2 from rfl,pow_add]
  exact mul_le_mul (by linarith only [hs,hl,ho]) (by linarith only [hs,hc,ho])
    (by positivity) (by positivity)

include h in
theorem sparse_charge {V : Type} [Fintype V]
    (hm : Fintype.card V ≤ n+2) {u : ℝ} (hu : 0 ≤ u)
    (hh : u ≤ (overhead n : ℝ)^40) :
    Sparse.weight n (Design.gap V n) u ≤ (overhead n : ℝ)^48 := by
  have ho : (2:ℝ)^20 ≤ overhead n := by exact_mod_cast overhead_min n
  have hm' : groupFactor n 1 * u ≤ (overhead n:ℝ)^44 :=
    (mul_le_mul h.harmonic hh hu (by positivity)).trans_eq (pow_add _ 4 40).symm
  have hc : groupFactor n 1 * u + 1 ≤ (overhead n:ℝ)^45 := by
    rw [pow_succ' _ 44]
    exact le_trans (by linarith only [hm',one_le_pow₀ (overhead_real n) (n:=44)] :
      _ ≤ 2*(overhead n:ℝ)^44)
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ overhead n by linarith only [ho])
        (by positivity))
  have hl : 16 * Design.gap V n ≤ (overhead n:ℝ)^3 :=
    (mul_le_mul_of_nonneg_left (h.gap hm) (by norm_num : (0:ℝ) ≤ 16)).trans
      ((mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ overhead n by linarith only [ho])
        (by positivity)).trans_eq (pow_succ' _ 2).symm)
  exact (mul_le_mul hl hc (add_nonneg
    (mul_nonneg (groupFactor_nonneg n zero_le_one) hu) zero_le_one)
      (by positivity)).trans_eq (pow_add _ 3 45).symm

end
end SFM.InformationCost.Large
