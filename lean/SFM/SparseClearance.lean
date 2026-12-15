module
public import SFM.SparseContact
public import SFM.InternalPriceBudget
import Mathlib.Tactic.Positivity

/-!
# Numerical clearance for sparse mixed cells

At a low coefficient the contact scale absorbs two internal atom trees.
At a high coefficient it need only absorb the tile radius and the
finite permutation tail. A nontrivial opposite atom is then charged
at the individual distance from the exposed atom.
-/

@[expose] public section
namespace SFM.Sparse
open Budget BaseField
noncomputable section

variable {s : Scale} {R C ε r a ζ : ℝ} {N : ℕ}

def treeCost (s : Scale) := s.p (-31647999)

def treeError (s : Scale) (r : ℝ) :=
  if r ≤ s.p (-960000) then treeCost s else 0

theorem treeError_nn (s : Scale) (r : ℝ) : 0 ≤ treeError s r := by
  unfold treeError treeCost
  split
  · exact s.nn _
  · exact le_rfl

theorem distant {p q d : ℝ} (hgap : 20 * s.p (-31360000) ≤ |p-q|)
    (hd : 9 * |p-q| ≤ 10 * (d + s.p (-31360000))) :
    treeCost s ≤ d / 5 := by
  unfold treeCost
  linarith only [hgap, hd, s.step_le (show (-31647999 : ℤ) < -31360000 by decide),
    s.nn (-31360000)]

theorem tail {N : ℕ} (hn : s.n ≤ N) :
    2 / (N : ℝ)^89 ≤ 2 * s.p (-64000000) := by
  have hp : 0 < (N : ℝ) := zero_lt_one.trans_le (s.one_le.trans hn)
  have he : s.p (-64000000) * s.n^2 = 1 := by
    rw [← InternalPrice.Rates.power, s.mul]
    exact s.pzero
  have hh : s.n^2 ≤ (N : ℝ)^89 :=
    (pow_le_pow_left₀ (zero_le_one.trans s.one_le) hn 2).trans
      (pow_le_pow_right₀ (s.one_le.trans hn) (by decide))
  rw [div_le_iff₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.symm.le.trans
    (mul_le_mul_of_nonneg_left hh (s.nn _))) zero_le_two |>.trans' (by norm_num)

structure Clearance (s : Scale) (R C ε r : ℝ) : Prop where
  large : stopTarget s r ≤ R
  loss_le : loss C ε ≤ s.p 1
  factor : 1 ≤ C
  positive : 0 < ε
  less : ε < 1
  rate : 0 < r
  bound : r ≤ 8

namespace Clearance

variable (h : Clearance s R C ε r)
include h

theorem pos : 0 < sep R C ε r :=
  sep_pos ((target_pos s r).trans_le h.large) h.factor h.positive h.less h.rate

theorem absolute : s.p (-32000354) ≤ sep R C ε r := by
  have hp := zero_lt_one.trans_le (loss_ge h.factor h.positive h.less)
  rw [sep, le_div_iff₀ (mul_pos hp h.rate), ← mul_assoc]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left h.loss_le (s.nn (-32000354)))
    h.bound h.rate.le (mul_nonneg (s.nn _) (s.nn _))
  rw [s.mul] at hh
  exact hh.trans ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right
    (by norm_num : (8 : ℝ) ≤ 32) (s.nn _)).trans
    ((s.step_le (show (-32000354 : ℤ) + 1 < -32000352 by decide)).trans
      ((target_min s r).trans h.large))))

theorem low (hr : r ≤ s.p (-960000)) : s.p (-30176001) ≤ sep R C ε r := by
  have hp := zero_lt_one.trans_le (loss_ge h.factor h.positive h.less)
  rw [sep, le_div_iff₀ (mul_pos hp h.rate)]
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul h.loss_le hr h.rate.le (s.nn _)) (s.nn (-30176001))
  rw [s.mul, s.mul] at hh
  have hl := h.large
  rw [stopTarget, ite_eq_left hr] at hl
  exact hh.trans hl

theorem trees : 256 * treeError s r ≤ sep R C ε r := by
  unfold treeError treeCost
  split
  · rename_i hr
    have h1 := s.step_le (show (-31647999 : ℤ) < -31647998 by decide)
    have h2 := s.step_le (show (-31647998 : ℤ) < -30176001 by decide)
    linarith only [h1, h2, h.low hr, s.nn (-31647999)]
  · rw [mul_zero]
    exact h.pos.le

theorem range (hn : s.n ≤ N) :
    8 * (2 / (N : ℝ) ^ 89 + 2 * (4 * treeError s r + 2 * (sep R C ε r / 1024))) ≤
      sep R C ε r := by
  have h1 := s.step_le (show (-64000000 : ℤ) < -63999999 by decide)
  have h2 := s.step_le (show (-63999999 : ℤ) < -32000354 by decide)
  linarith only [tail hn, h.trees, h.absolute, h1, h2, s.nn (-64000000)]

end Clearance

theorem Grid.clearance {n m d j k : ℕ} (g : Grid s n m r a ε ζ d)
    (hk : k < j) (hc : 1 ≤ C) (hr : 0 < r) (hf : loss C ε ≤ s.p 1) :
    Clearance s (period ζ (d+j) k) C ε r := by
  refine ⟨g.span.cap_min.trans ?_, hf, hc, g.positive, g.lt_one, hr, g.span.rate⟩
  have hpow := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    (show d ≤ d+j-k by omega)
  exact (mul_le_mul_of_nonneg_right hpow g.tick.pos.le).trans
    (le_mul_of_one_le_left (span_pos g.tick.pos _).le one_le_two)

end
end SFM.Sparse
