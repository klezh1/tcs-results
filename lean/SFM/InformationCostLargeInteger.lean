module
public import SFM.InformationCostLarge
public import SFM.RepairDyadic
public import SFM.FiniteMenuParameters

/-!
# Common integer estimates for physical sizing

The logarithmic factor includes room for fixed coefficients and the
two pinned labels. The resolution of every valid dyadic mesh is
bounded by twice the logarithm of the dimension up to rounding.
-/

@[expose] public section
namespace SFM.InformationCost
open Budget FiniteMenu Repair
open scoped Classical
noncomputable section

variable {s : Scale} {n : ℕ}

theorem overhead_min (n : ℕ) : 2^20 ≤ overhead n :=
  Nat.le_mul_of_pos_right _ (Sparse.levels_pos _)

theorem overhead_one (n : ℕ) : 1 ≤ overhead n :=
  le_trans (by decide : 1 ≤ 2^20) (overhead_min n)

theorem overhead_real (n : ℕ) : 1 ≤ (overhead n : ℝ) := by exact_mod_cast overhead_one n

theorem levels_twice {m : ℕ} (hm : m ≤ 2*n) :
    2^20 * Sparse.levels m ≤ overhead n := by
  unfold overhead Sparse.levels
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.clog_mono_right 2 hm) _)

theorem clog_overhead {a : ℕ} (ha : a ≤ 64) :
    Nat.clog 2 (n^a) + 1 ≤ overhead n := by
  have h₁ := Nat.pow_le_pow_left (le_trans (Nat.le_mul_of_pos_left n (by decide : 0 < 2))
    (Sparse.pow_levels (2*n)).le) a
  rw [← pow_mul] at h₁
  have h₂ := Nat.clog_le_of_le_pow h₁
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ ha)
  have h₄ := Sparse.levels_pos (2*n)
  unfold overhead
  omega

namespace Large

variable (h : Large s n)
include h

theorem levels_scaled {m : ℕ} (hm : m ≤ n+2) :
    2^20 * Sparse.levels m ≤ overhead n :=
  levels_twice (by have := h.two; omega)

theorem levels {m : ℕ} (hm : m ≤ n+2) : Sparse.levels m ≤ overhead n :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^20)).trans (h.levels_scaled hm)

theorem clog {a : ℕ} (ha : a ≤ 64) : Nat.clog 2 (n^a) + 1 ≤ overhead n := by
  have _ := h.two
  exact clog_overhead ha

theorem unit_cost : (overhead n : ℝ) ≤ s.p 1 := by simpa using h.cost 1 (by decide)

theorem dyadic {d : ℕ} (hd : Dyadic.Good s d) : 2^d ≤ n^2 := by
  have hh := (s.mono (show (-64000000:ℤ) ≤ -32000384 by decide)).trans hd.lower
  have he := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Dyadic.size d))).trans_eq
    (Dyadic.size_unit d)
  have h' : (Dyadic.size d : ℝ) ≤ (n:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (s.positive (-64000000))
    rw [← h.actual,sq,← s.unit,s.mul,s.mul,show 32000000 + 32000000 + (-64000000:ℤ) = 0 by
      decide,s.pzero]
    exact he
  unfold Dyadic.size at h'
  exact_mod_cast h'

theorem dyadic_depth {d : ℕ} (hd : Dyadic.Good s d) : d + 1 ≤ overhead n := by
  have hs := Nat.clog_mono_right 2 (h.dyadic hd)
  rw [Nat.clog_pow _ _ (by decide)] at hs
  exact (Nat.add_le_add_right hs 1).trans (clog_overhead (by decide))

theorem mesh {d : ℕ} (hd : Dyadic.Good s d) : (d:ℝ) + 1 ≤ s.p 1 :=
  le_trans (by exact_mod_cast h.dyadic_depth hd : (d:ℝ) + 1 ≤ (overhead n:ℝ)) h.unit_cost

omit h in
theorem repeat_count (n : ℕ) : Parameters.repeats n + 1 ≤ overhead n := by
  unfold Parameters.repeats Parameters.layers overhead Sparse.levels
  omega

theorem repetitions : (Parameters.repeats n : ℝ) + 1 ≤ s.p 1 :=
  le_trans (by exact_mod_cast repeat_count n :
    (Parameters.repeats n : ℝ) + 1 ≤ (overhead n:ℝ)) h.unit_cost

end Large
end
end SFM.InformationCost
