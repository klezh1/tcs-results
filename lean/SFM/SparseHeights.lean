module
public import SFM.SparseScales
public import SFM.SparsePersistence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common finite list of heights

The public heights are T·2^j/α. Thus the measured span αh is
exactly j folds above the stopping span. All
positive witnesses occur in a list of length at most 1+clog₂(n²).
-/

@[expose] public section
namespace SFM.Sparse
open Budget EpochCounts Finset Layers
noncomputable section

variable {s : Scale} {r a T b m : ℝ}

def height (a T : ℝ) (j : ℕ) := T * (2 : ℝ)^j / a

theorem height_succ (a T : ℝ) (j : ℕ) :
    height a T (j+1) = 2 * height a T j := by
  unfold height
  rw [pow_succ]
  ring

theorem height_span (ha : 0 < a) (T : ℝ) (j : ℕ) :
    a * height a T j = (2 : ℝ)^j * T := by
  rw [height, mul_div_cancel₀ _ ha.ne', mul_comm]

abbrev HeightIndex (n : ℕ) := Fin (Nat.clog 2 (n^2) + 1)

/-- Use a height only when it is within the support and has a nonempty
fold list. Other slots can be replaced by zero. -/
def active (a T r : ℝ) (j : ℕ) := 0 < j ∧ height a T j ≤ r

structure Span (s : Scale) (r a T : ℝ) : Prop where
  rate : r ≤ 8
  slope_min : s.p (-2) ≤ a
  slope_max : a ≤ 1
  cap_min : stopTarget s r ≤ T
  cap_max : T ≤ 2 * stopTarget s r

namespace Span

theorem slope_pos (h : Span s r a T) : 0 < a := (s.positive _).trans_le h.slope_min

theorem cap_pos (h : Span s r a T) : 0 < T := (target_pos s r).trans_le h.cap_min

theorem height_pos (h : Span s r a T) (j : ℕ) : 0 < height a T j :=
  div_pos (mul_pos h.cap_pos (by positivity)) h.slope_pos

theorem first (h : Span s r a T) :
    16 * height a T 0 ≤ baseFloor s r := by
  have h1 : 1 ≤ s.p 2 * a :=
    (show s.p 2 * s.p (-2) = 1 by rw [s.mul]; exact s.pzero).symm.le.trans
      (mul_le_mul_of_nonneg_left h.slope_min (s.nn 2))
  have ht : height a T 0 ≤ s.p 2 * T := by
    rw [height, pow_zero, mul_one, div_le_iff₀ h.slope_pos, mul_right_comm]
    exact le_mul_of_one_le_left h.cap_pos.le h1
  have hu := mul_le_mul_of_nonneg_left h.cap_max (s.nn 2)
  linarith only [ht, hu, room s r]

theorem last (h : Span s r a T) {n : ℕ} (hn : s.n = n) :
    2 ≤ height a T (Nat.clog 2 (n^2)) := by
  have hlim : (s.n : ℝ)^2 ≤ (2 : ℝ)^(Nat.clog 2 (n^2)) := by
    rw [hn]
    exact_mod_cast Nat.le_pow_clog (show 1 < 2 by decide) (n^2)
  have hn' : s.p 64000000 = s.n ^ 2 := by rw [sq, ← s.unit, s.mul]; rfl
  have hh := mul_le_mul ((target_min s r).trans h.cap_min) (hn'.le.trans hlim)
    (s.nn _) h.cap_pos.le
  rw [s.mul] at hh
  have hp := s.step_le (show (0 : ℤ) < -32000352 + 64000000 by decide)
  rw [s.pzero] at hp
  rw [height, le_div_iff₀ h.slope_pos]
  linarith only [hh, hp, h.slope_max]

/-- Choose the least height reaching m/8, before any measurements.
The same finite list works for all pairs and all later resets. -/
theorem choose (h : Span s r a T) {n : ℕ} (hn : s.n = n)
    (hm : 2 * baseFloor s r ≤ m) (hm' : m ≤ 2 * r) :
    ∃ j : HeightIndex n, active a T r j ∧
      T < a * height a T j ∧ m ≤ 8 * height a T j ∧ 4 * height a T j ≤ m := by
  have hlast : m ≤ 8 * height a T (Nat.clog 2 (n^2)) := by
    linarith only [hm', h.rate, h.last hn]
  have hgood : ∃ j : ℕ, m ≤ 8 * height a T j := ⟨_, hlast⟩
  have hindex := Nat.find_min' hgood hlast
  have h0 := Nat.find_spec hgood
  cases hj : Nat.find hgood with
  | zero =>
    rw [hj] at h0
    linarith only [h0, hm, h.first, h.height_pos 0]
  | succ j =>
    rw [hj] at hindex h0
    have hmin := lt_of_not_ge (Nat.find_min hgood (m := j) (by omega))
    have hlt : 4 * height a T (j+1) ≤ m := by rw [height_succ]; linarith
    have hpow := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := j)
    refine ⟨⟨j+1, Nat.lt_succ_of_le hindex⟩,
      ⟨Nat.succ_pos _, by change height a T (j+1) ≤ r; linarith only
        [hlt,hm',h.height_pos (j+1)]⟩, ?_, h0, hlt⟩
    rw [height_span h.slope_pos]
    change T < (2:ℝ)^(j+1) * T
    rw [pow_succ]
    linarith only [h.cap_pos, mul_le_mul_of_nonneg_right hpow h.cap_pos.le]

/-- At every height witnessing a pair, a perturbation at most
p(-31359999) fits the persistence allowance for a low support. -/
theorem survives (h : Span s r a T) (L : ℝ) (hL : 0 < L) (hL' : 1024 * L ≤ s.p 1)
    (hm : 2 * baseFloor s r ≤ m) (j : ℕ) (hj : m ≤ 8 * height a T j)
    (hb : b = 0 ∨ (r ≤ s.p (-960000) ∧ b ≤ s.p (-31359999))) :
    b ≤ height a T j / (1024 * L) := by
  rcases hb with rfl | ⟨hr,hb⟩
  · exact div_nonneg (h.height_pos j).le (by positivity)
  rw [baseFloor, ite_eq_left hr] at hm
  rw [le_div_iff₀ (by positivity)]
  have hs := mul_le_mul hb hL' (by positivity : 0 ≤ 1024 * L) (s.nn _)
  rw [s.mul] at hs
  have ht := s.step_le (show (-31359999 : ℤ) + 1 < -31040512 by decide)
  linarith only [hs, ht, hm, hj, s.nn (-31359999 + 1)]

end Span

end
end SFM.Sparse
