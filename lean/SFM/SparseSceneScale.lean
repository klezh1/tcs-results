module
public import SFM.SparseBoardSeparation
import Mathlib.Tactic.Positivity

/-!
# Uniform public radii for the signed scene

The same logarithmic depth serves the coarse pilot and the tie
witness. It depends only on the physical input size.
-/

@[expose] public section
namespace SFM.Sparse.SceneScale
open Budget
noncomputable section

def depth (n : ℕ) := Nat.clog 2 (n^5)

def floor (s : Scale) := s.p (-32000320)

variable {s : Scale} {n : ℕ} {C u D : ℝ}

theorem large (hs : s.n = n) : 32 ≤ n := by
  have h := s.step_le (show (0:ℤ) < 32000000 by decide)
  rw [s.pzero,mul_one,s.unit,hs] at h
  exact_mod_cast h

theorem depth_pos (hs : s.n = n) : 0 < depth n := by
  have h := large hs
  exact Nat.clog_pos (by decide) (one_lt_pow₀ (by omega : 1 < n) (by decide))

theorem depth_upper (hs : s.n = n) : depth n ≤ n^64 := by
  have h := large hs
  exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n^5)).le).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem lower (hs : s.n = n) : 1 / (n:ℝ)^3 ≤ floor s/2 := by
  have hn : 0 < (n:ℝ) := hs ▸ zero_lt_one.trans_le s.one_le
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by norm_num),
    floor,pow_succ,sq,← hs,← s.unit,s.mul,s.mul,s.mul]
  have hh := s.step_le (show (0:ℤ) < -32000320 + (32000000 + 32000000 + 32000000) by decide)
  rw [s.pzero] at hh
  linarith only [hh]

theorem upper (hs : s.n = n) (hc : C ≤ s.p 1) (hu : 0 ≤ u) (hh : u ≤ 8) :
    max (C*u) (floor s/2) ≤ (n:ℝ) := by
  have hm := mul_le_mul hc hh hu (s.nn _)
  have hk := s.step_le (show (1:ℤ) < 32000000 by decide)
  rw [s.unit,hs] at hk
  have hf : floor s ≤ (n:ℝ) :=
    (s.mono (show (-32000320:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans hs)
  apply max_le
  · linarith only [hm,hk,s.nn 1]
  · linarith only [hf,Nat.cast_nonneg (α := ℝ) n]

theorem reach (hs : s.n = n) :
    1 + 2*(n:ℝ) ≤ (2:ℝ)^depth n * (floor s/2) := by
  have h₁ : (32:ℝ) ≤ n := by exact_mod_cast large hs
  have hn : 0 < (n:ℝ) := by linarith only [h₁]
  have hp : (n:ℝ)^5 ≤ (2:ℝ)^depth n := by
    exact_mod_cast Nat.le_pow_clog (show 1 < 2 by decide) (n^5)
  calc
    _ ≤ (n:ℝ)^2 := by nlinarith only [h₁]
    _ = (n:ℝ)^5 * (1 / (n:ℝ)^3) := by field_simp
    _ ≤ _ := mul_le_mul hp (lower hs) (by positivity) (by positivity)

theorem aspect (hs : s.n = n) (hc : C ≤ s.p 1) (hu : 0 ≤ u) (hh : u ≤ 8)
    (hd : D ≤ 1) : D + 2*(C*u) ≤ 2^depth n * max (C*u) (floor s/2) := by
  have hm := (le_max_left _ _).trans (upper hs hc hu hh)
  exact (add_le_add hd (mul_le_mul_of_nonneg_left hm zero_le_two)).trans
    ((reach hs).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

theorem tie (hs : s.n = n) (hd : D ≤ 1) : D ≤ 2^depth n * (floor s/2) :=
  hd.trans ((le_add_of_nonneg_right (by positivity)).trans (reach hs))

end
end SFM.Sparse.SceneScale
