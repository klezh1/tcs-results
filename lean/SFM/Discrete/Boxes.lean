module

public import SFM.Discrete.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Counts of lattice cubes

Bernoulli's inequality bounds the loss of volume when a layer is removed
from a cube. We use it both in label space, to choose a fixed padding,
and in the space of measured fields, to lower bound the sum of the cone
on its central slice.
-/

@[expose] public section

namespace SFM.Discrete

open Finset SFM.Widths

noncomputable section

theorem cube_card (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    (cube ι r).card = (2 * r + 1) ^ Fintype.card ι := by
  have h : (span r).card = 2 * r + 1 := by
    rw [span, Int.card_Icc]
    omega
  rw [cube, Fintype.card_piFinset, prod_const, card_univ, h]

theorem cube_card_pos (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    0 < ((cube ι r).card : ℝ) := by
  rw [cube_card]
  positivity

/-- Bernoulli's inequality at side length `2 * r + 1`, with denominators cleared. -/
private theorem inner_pow {r k : ℝ} (hk : 0 ≤ k) (hkr : k ≤ r) (n : ℕ) :
    (r - (n : ℝ) * k) * (2 * r + 1) ^ n ≤ r * (2 * (r - k) + 1) ^ n := by
  have hr : 0 ≤ r := hk.trans hkr
  cases n with
  | zero => simp
  | succ n =>
    have h := pow_add_mul_le_add_pow (a := 2 * r + 1) (b := -(2 * k))
      (by positivity) (by linarith) (n + 1)
    rw [Nat.succ_sub_one, show 2 * r + 1 + -(2 * k) = 2 * (r - k) + 1 by ring] at h
    apply le_trans _ (mul_le_mul_of_nonneg_left h hr)
    rw [pow_succ]
    linarith only [show 0 ≤ ((n + 1 : ℕ) : ℝ) * k * (2 * r + 1) ^ n by positivity]

private theorem inner_cube (ι : Type*) [Fintype ι] [DecidableEq ι] {r k : ℕ} (hk : k ≤ r) :
    ((r : ℝ) - (Fintype.card ι : ℝ) * k) * (cube ι r).card ≤
      (r : ℝ) * (cube ι (r - k)).card := by
  simp only [cube_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_sub hk]
  exact inner_pow (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) _

/-- Choosing `b = 2 * card ι * c + 1` bounds the volume ratio at every
subsequent time scale, even when the label type is empty. -/
theorem exists_padding (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ℕ) :
    ∃ b : ℕ, ((cube ι (b + c)).card : ℝ) ≤ 2 * ((cube ι b).card : ℝ) := by
  let b := 2 * Fintype.card ι * c + 1
  refine ⟨b, ?_⟩
  have h := inner_cube ι (Nat.le_add_left c b)
  rw [Nat.add_sub_cancel, Nat.cast_add] at h
  have hr : 0 < (b : ℝ) + c := by
    unfold b
    positivity
  have hfac : (b : ℝ) + c ≤ 2 * (b + (c : ℝ) - (Fintype.card ι : ℝ) * c) := by
    unfold b
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) c]
  apply (mul_le_mul_iff_right₀ hr).mp
  apply le_trans (mul_le_mul_of_nonneg_right hfac (cube_card_pos ι (b + c)).le)
  linarith only [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mem_cube_radius {r : ℕ} {z : ι → ℤ} :
    z ∈ cube ι r ↔ radius z ≤ r := by
  rw [mem_cube, radius_le_iff]
  simp only [mem_span, ← Int.natCast_natAbs, Int.ofNat_le]

private theorem layer_sum (ι : Type*) [Fintype ι] [DecidableEq ι] (R d k : ℕ) :
    (∑ z ∈ cube ι R, if radius z ≤ R - d then (k : ℝ) else 0) =
      (k : ℝ) * (cube ι (R - d)).card := by
  have h : (cube ι R).filter (fun z => radius z ≤ R - d) = cube ι (R - d) := by
    ext z
    simp only [mem_filter, mem_cube_radius]
    omega
  rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_comm]

/-- Count two layers of height `k` inside the time-zero slice. -/
private theorem two_layers (ι : Type*) [Fintype ι] [DecidableEq ι] {R k : ℕ}
    (hk : 2 * k ≤ R) :
    (k : ℝ) * (((cube ι (R - k)).card : ℝ) + (cube ι (R - 2 * k)).card) ≤
      ∑ z ∈ cube ι R, cone R 0 z := by
  rw [mul_add, ← layer_sum ι R k k, ← layer_sum ι R (2 * k) k, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  simp only [cone, abs_zero, mul_zero, sub_zero]
  split_ifs <;> norm_cast <;> rw [Int.subNatNat_eq_coe] <;> omega

/-- After clearing the factor `R`, the excess in the two-layer bound
is at least `(R - 2 * n * k) * (6 * n * k - R) * m`. -/
private theorem layers_bound {R n k m m₁ m₂ s : ℝ}
    (hR : 0 < R) (hn : 0 ≤ n) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hlo : 2 * n * k ≤ R) (hhi : R ≤ 6 * n * k)
    (h₁ : (R - n * k) * m ≤ R * m₁) (h₂ : (R - n * (2 * k)) * m ≤ R * m₂)
    (hs : k * (m₁ + m₂) ≤ s) : R * m ≤ 4 * n * s := by
  have hfac := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)) hm
  have hvol := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0 ≤ 4 * n * k by positivity)
  have hsum := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * n * R by positivity)
  apply (mul_le_mul_iff_right₀ hR).mp
  linarith only [hfac, hvol, hsum]

/-- The mean slack of the cube is at least `R / (4 * card ι)`. Taking
two layers absorbs the rounding of `R / (2 * card ι)` to an integer. -/
theorem cube_slack [Nonempty ι] {R : ℕ} (hR : 2 * Fintype.card ι ≤ R) :
    (R : ℝ) * ((cube ι R).card : ℝ) ≤
      4 * (Fintype.card ι : ℝ) * ∑ z ∈ cube ι R, cone R 0 z := by
  let n := Fintype.card ι
  let k := R / (2 * n)
  have hn : 0 < n := Fintype.card_pos
  have hn' : 0 < 2 * n := by omega
  have hk : 0 < k := Nat.div_pos hR hn'
  have hlo : 2 * n * k ≤ R := Nat.mul_div_le R _
  have hhi : R ≤ 6 * n * k := by
    have ha : R < 2 * n * (k + 1) := Nat.lt_mul_div_succ R hn'
    have hb : 2 * n * 1 ≤ 2 * n * k := Nat.mul_le_mul_left _ hk
    nlinarith only [ha, hb]
  have hkR : 2 * k ≤ R := (Nat.mul_le_mul_right k (show 2 ≤ 2 * n by omega)).trans hlo
  have h₂ := inner_cube ι hkR
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₂
  exact layers_bound (Nat.cast_pos.mpr (hn'.trans_le hR)) (Nat.cast_nonneg n)
    (Nat.cast_nonneg k) (cube_card_pos ι R).le (by exact_mod_cast hlo)
    (by exact_mod_cast hhi) (inner_cube ι (show k ≤ R by omega)) h₂ (two_layers ι hkR)

end

end SFM.Discrete
