module

public import SFM.InformationCostLargeInteger

/-!
# A common allowance for coordinate installation and repair

The joint allowance includes both geometry systems in each reset.
A single coordinate budget can be chosen in advance of the prior,
the layout and all posterior-dependent cardinalities.
-/

@[expose] public section
namespace SFM.InformationCost
open Budget FiniteMenu Repair
open scoped Classical
noncomputable section

variable {s : Scale} {n : ℕ}

def pool (n : ℕ) := overhead n ^ 1024

private theorem nat_power {d k : ℕ} (i : ℕ) (hi : 1 ≤ i) (h : d ≤ k) :
    i^d ≤ i^k := Nat.pow_le_pow_right hi h

theorem pool_covers {d : ℕ} (n : ℕ) (hd : d ≤ 1024) : overhead n ^ d ≤ pool n := by
  exact nat_power _ (overhead_one n) hd

theorem pool_overhead (n : ℕ) : overhead n ≤ pool n := by
  exact (pow_one _).symm.le.trans (pool_covers n (by decide : 1 ≤ 1024))

theorem pool_min (n : ℕ) : 8194 ≤ pool n :=
  (show 8194 ≤ 2^20 by decide).trans ((overhead_min n).trans (pool_overhead n))

theorem pool_levels (n : ℕ) : 4 * Sparse.levels n ≤ pool n :=
  ((Nat.mul_le_mul_right _ (show 4 ≤ 2^20 by decide)).trans
    (levels_twice (show n ≤ 2*n by omega))).trans (pool_overhead n)

namespace Large

variable (h : Large s n)
include h

theorem joint : 64 * (((2*pool n : ℕ) : ℝ))^4 ≤ s.p 1 := by
  have hk : (1024 : ℝ) ≤ overhead n := by
    exact_mod_cast (show 1024 ≤ 2^20 by decide).trans (overhead_min n)
  rw [pool,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_pow,← mul_assoc,← pow_mul]
  calc
    _ ≤ (overhead n:ℝ) * (overhead n:ℝ)^(1024*4) :=
      mul_le_mul_of_nonneg_right ((show (64:ℝ)*2^4 ≤ 1024 by norm_num).trans hk)
        (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := (pow_succ' _ _).symm
    _ ≤ _ := h.cost _ (by decide)

theorem reserve : 64 * (pool n:ℝ)^4 ≤ s.p 1 :=
  le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_left (pool n) (by decide : 0 < 2))) 4) (by norm_num)) h.joint

theorem pool_cost : (pool n : ℝ) ≤ s.p 1 := by
  rw [pool,Nat.cast_pow]
  exact h.cost _ (by decide)

end Large
end
end SFM.InformationCost
