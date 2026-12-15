module

public import SFM.BaseFieldContactDeck
public import SFM.LiveProgressSize
public import SFM.InternalPricePrimaryRecord
import Mathlib.Tactic.Positivity

/-!
# The primary subdivision

The angular pitch is the width divided by an integer. A single integer
works for every physical window and every state of the controller.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open InformationCost
noncomputable section

def subdivision (s : Budget.Scale) (n : ℕ) := ⌈(overhead n:ℝ)^6 * s.p 64⌉₊

variable {s : Budget.Scale} {n d : ℕ} {V : Type} [Fintype V]

theorem subdivision_pos (s : Budget.Scale) (n : ℕ) : 0 < subdivision s n := by
  apply Nat.ceil_pos.mpr
  have ho := overhead_one n
  have hp := s.positive 64
  positivity

theorem subdivision_pool (s : Budget.Scale) (n : ℕ) :
    (subdivision s n : ℝ) ≤ (pool n:ℝ) * s.p 64 := by
  have hs : 1 ≤ s.p 64 := s.pzero.symm.le.trans (s.mono (by decide))
  have ht : 1 < overhead n := (by decide : 1 < 2^20).trans_le (overhead_min n)
  have hp : (overhead n:ℝ)^6 + 1 ≤ (pool n:ℝ) := by
    have hh : overhead n ^ 6 + 1 ≤ pool n :=
      (Nat.pow_lt_pow_right ht (show 6 < 7 by decide)).trans_le
        (pool_covers n (d := 7) (by decide))
    exact_mod_cast hh
  have hu := (Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 6)
    (s.nn 64) : 0 ≤ (overhead n:ℝ)^6 * s.p 64)).le
  exact hu.trans ((add_le_add le_rfl hs).trans (by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right hp (s.nn _)))

theorem subdivision_le (h : Large s n) :
    (subdivision s n : ℝ) ≤ s.p 65 :=
  (subdivision_pool s n).trans ((mul_le_mul_of_nonneg_right h.pool_cost
    (s.nn _)).trans_eq (s.mul _ _))

theorem subdivision_bound (h : Large s n) : subdivision s n ≤ n := by
  exact_mod_cast (subdivision_le h).trans ((s.mono (show (65:ℤ) ≤ 32000000 by decide)).trans_eq
    (s.unit.trans h.actual))

theorem subdivision_ge (h : Large s n) (hm : Fintype.card V ≤ n + 2)
    (hd : Repair.Dyadic.Good s d) :
    16384 * contactFactor d * s.p 64 * Design.distortion V ≤ (subdivision s n : ℝ) := by
  have hc : (16384:ℝ) ≤ overhead n := by
    exact_mod_cast (show 16384 ≤ 2^20 by decide).trans (overhead_min n)
  have hl : (d:ℝ)+1 ≤ overhead n := by exact_mod_cast h.dyadic_depth hd
  have hg : Design.distortion V ≤ overhead n := by
    rw [Design.distortion, Boost.distortion]
    linarith only [h.grid_cost hm,Nat.cast_nonneg (α := ℝ) (Sparse.levels (Fintype.card V))]
  have hn : 0 ≤ Design.distortion V := by unfold Design.distortion Boost.distortion; positivity
  have he : contactFactor d ≤ (overhead n:ℝ)^2 := by
    rw [contactFactor, plateau, div_div_eq_mul_div,div_one,sq,← mul_assoc]
    exact mul_le_mul (by linarith only [hc]) hl (by positivity) (by positivity)
  apply le_trans _ (Nat.le_ceil ((overhead n:ℝ)^6 * s.p 64))
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (s.nn _)
  have hh : 1 ≤ (overhead n:ℝ) := Nat.one_le_cast.mpr (overhead_one n)
  refine (mul_le_mul (mul_le_mul hc he (contactFactor_pos d).le (by positivity))
    hg hn (by positivity)).trans ?_
  rw [← pow_succ',← pow_succ]
  exact pow_le_pow_right₀ hh (by decide)

end
end SFM.LiveProgress.Reset
