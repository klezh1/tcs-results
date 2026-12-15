module

public import SFM.FiniteMenuBound

/-!
# Exact signs and oscillation of recorded ratios

Read a bounded normalized scalar by signed comparisons with a rational
mesh, even for a tiny positive denominator. The numerator and denominator
belong to the original measured family. The extra signs are terminal
observations, so none is recursively substituted as a new coefficient.
This grid is separate from the fair-bit simulation of ratio coins.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

variable {Q : Type} {F G : Finset (Form Q)} {R m : ℕ} {a b : Form Q} {h : List Q}

def cut (a b : Form Q) (m : ℕ) (z : ℤ) : Form Q :=
  a.combine b m (-(z : ℚ))

def grid (F : Finset (Form Q)) (R m : ℕ) : Finset (Form Q) :=
  F ∪ listForms fun v : ↥F × ↥F × Fin (2 * (m * R) + 1) =>
    cut v.1.val v.2.1.val m ((v.2.2.val : ℤ) - (m * R : ℕ))

theorem subset_grid (F : Finset (Form Q)) (R m : ℕ) : F ⊆ grid F R m :=
  fun _ h => mem_union_left _ h

theorem cut_mem (ha : a ∈ F) (hb : b ∈ F) {z : ℤ}
    (hl : -((m * R : ℕ) : ℤ) ≤ z) (hu : z ≤ ((m * R : ℕ) : ℤ)) :
    cut a b m z ∈ grid F R m := by
  let j : Fin (2 * (m * R) + 1) := ⟨(z + (m * R : ℕ)).toNat, by omega⟩
  have hj : (j.val : ℤ) - (m * R : ℕ) = z := by dsimp [j]; omega
  refine mem_union_right _ (mem_image.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩,j), mem_univ _, ?_⟩)
  exact congrArg (cut a b m) hj

theorem cut_supported (sa : a.Supported h) (sb : b.Supported h) (m : ℕ) (z : ℤ) :
    (cut a b m z).Supported h := Form.combine_supported sa sb _ _

variable [Fintype Q] {x y : Q → ℝ}

theorem cut_iff (hp : 0 < b.eval x) (m : ℕ) (z : ℤ) :
    0 ≤ (cut a b m z).eval x ↔ (z : ℝ) ≤ (m : ℝ) * (a.eval x / b.eval x) := by
  rw [cut, Form.eval_combine, Rat.cast_natCast, Rat.cast_neg, Rat.cast_intCast,
    ← mul_div_assoc, le_div_iff₀ hp, neg_mul, ← sub_eq_add_neg, sub_nonneg]

private theorem floor_mem {u : ℝ} (hu : |u| ≤ (R : ℝ)) (m : ℕ) :
    -((m * R : ℕ) : ℤ) ≤ ⌊(m : ℝ) * u⌋ ∧ ⌊(m : ℝ) * u⌋ ≤ ((m * R : ℕ) : ℤ) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hu
  constructor
  · rw [Int.le_floor, Int.cast_neg, Int.cast_natCast, Nat.cast_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
  · apply Int.floor_le_floor (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m)) |>.trans
    rw [← Nat.cast_mul, Int.floor_natCast]

/-- Equality of the supported signs determines the grid cell. -/
theorem ratio_floor_le (hg : grid F R m ⊆ G) (ha : a ∈ F) (hb : b ∈ F)
    (sa : a.Supported h) (sb : b.Supported h) (he : observe G x h = observe G y h)
    (px : 0 < b.eval x) (py : 0 < b.eval y) (hx : |a.eval x / b.eval x| ≤ (R : ℝ)) :
    ⌊(m : ℝ) * (a.eval x / b.eval x)⌋ ≤ ⌊(m : ℝ) * (a.eval y / b.eval y)⌋ := by
  obtain ⟨hl, hu⟩ := floor_mem hx m
  have hc := (sign_congr (hg (cut_mem ha hb hl hu)) (cut_supported sa sb _ _) he).1
  rw [cut_iff px, cut_iff py] at hc
  exact Int.le_floor.mpr (hc.mp (Int.floor_le _))

private theorem scaled_distance {u v : ℝ} (hm : 0 < (m : ℝ))
    (he : ⌊(m : ℝ) * u⌋ = ⌊(m : ℝ) * v⌋) : |u - v| ≤ 1 / (m : ℝ) := by
  have hlu := Int.floor_le ((m : ℝ) * u)
  have hhu := Int.lt_floor_add_one ((m : ℝ) * u)
  have hlv := Int.floor_le ((m : ℝ) * v)
  have hhv := Int.lt_floor_add_one ((m : ℝ) * v)
  rw [he] at hlu hhu
  rw [le_div_iff₀ hm, ← abs_of_pos hm, ← abs_mul, abs_le]
  constructor <;> linarith

/-- No positive lower bound on the scale is used. -/
theorem ratio_distance (hg : grid F R m ⊆ G) (ha : a ∈ F) (hb : b ∈ F)
    (sa : a.Supported h) (sb : b.Supported h) (he : observe G x h = observe G y h)
    (hm : 0 < m) (px : 0 < b.eval x)
    (hx : |a.eval x / b.eval x| ≤ (R : ℝ)) (hy : |a.eval y / b.eval y| ≤ (R : ℝ)) :
    |a.eval x / b.eval x - a.eval y / b.eval y| ≤ 1 / (m : ℝ) := by
  have py : 0 < b.eval y := lt_of_not_ge fun hby =>
    px.not_ge ((sign_congr (hg (subset_grid F R m hb)) sb he).2.mpr hby)
  exact scaled_distance (Nat.cast_pos.mpr hm) (le_antisymm
    (ratio_floor_le hg ha hb sa sb he px py hx)
    (ratio_floor_le hg ha hb sa sb he.symm py px hy))

/-- Total oscillation of an adaptively chosen vector of measured readings.
Each coordinate can have its own fresh denominator. -/
theorem vector_distance {ι : Type} [Fintype ι] (A B : ι → Form Q)
    (hg : grid F R m ⊆ G) (ha : ∀ i, A i ∈ F) (hb : ∀ i, B i ∈ F)
    (sa : ∀ i, (A i).Supported h) (sb : ∀ i, (B i).Supported h)
    (he : observe G x h = observe G y h) (hm : 0 < m) (px : ∀ i, 0 < (B i).eval x)
    (hx : ∀ i, |(A i).eval x / (B i).eval x| ≤ (R : ℝ))
    (hy : ∀ i, |(A i).eval y / (B i).eval y| ≤ (R : ℝ)) :
    (∑ i, |(A i).eval x / (B i).eval x - (A i).eval y / (B i).eval y|) ≤
      (Fintype.card ι : ℝ) / m := by
  refine (sum_le_sum fun i _ =>
    ratio_distance hg (ha i) (hb i) (sa i) (sb i) he hm (px i) (hx i) (hy i)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem reading_precision {ι : Type} [Fintype ι] {n : ℕ}
    (hn : 2 ≤ n) (hi : Fintype.card ι ≤ n + 1)
    (A B : ι → Form Q) (hg : grid F (n ^ 10) (n ^ 202) ⊆ G)
    (ha : ∀ i, A i ∈ F) (hb : ∀ i, B i ∈ F)
    (sa : ∀ i, (A i).Supported h) (sb : ∀ i, (B i).Supported h)
    (he : observe G x h = observe G y h) (px : ∀ i, 0 < (B i).eval x)
    (hx : ∀ i, |(A i).eval x / (B i).eval x| ≤ (n : ℝ) ^ 10)
    (hy : ∀ i, |(A i).eval y / (B i).eval y| ≤ (n : ℝ) ^ 10) :
    (∑ i, |(A i).eval x / (B i).eval x - (A i).eval y / (B i).eval y|) ≤
      1 / (n : ℝ) ^ 200 := by
  have hn' : 0 < n := by omega
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  refine (vector_distance A B hg ha hb sa sb he (pow_pos hn' _) px
    (by simpa only [Nat.cast_pow] using hx) (by simpa only [Nat.cast_pow] using hy)).trans ?_
  have hk : Fintype.card ι ≤ n ^ 2 := hi.trans (by nlinarith)
  have hk' : (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hk
  rw [Nat.cast_pow, div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _), one_mul,
    show (202 : ℕ) = 2 + 200 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right hk' (pow_pos hp _).le

end
end SFM.FiniteMenu
