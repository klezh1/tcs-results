module

public import SFM.BaseFieldCounts
import Mathlib.Tactic.Positivity

/-!
# Priority of a stable run and the weighted residual

The real-valued priority is used only in the comparison proof. The
algorithm orders by two small integer keys. Different leading keys
produce gain at least the coarse window scale, while equal leading
keys use the fine mesh scale.
-/

@[expose] public section
namespace SFM.BaseField.Slots
open Finset Widths
noncomputable section

variable {α Z : Type} [Fintype α] [DecidableEq α] [Fintype Z]
  {N : ℕ} {a b h u : ℝ} {q : α → ℝ} {z : Z → α → ℝ} {F G : Finset α}

/-- Both masks, first mask only, second mask only, neither. -/
def category (F G : Finset α) (i : α) : ℕ :=
  (if i ∈ F then 2 else 0) + (if i ∈ G then 1 else 0)

omit [Fintype α] in
theorem category_bound (F G : Finset α) (i : α) : category F G i ≤ 3 := by
  rw [category]
  split_ifs <;> decide

def priority (N : ℕ) (b u h : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (F G : Finset α) (i : α) :=
  8 * mult Z * h * category F G i + u * tally N b u q z i

def invertedPair (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (F G : Finset α) (i j : α) : Prop :=
  category F G i < category F G j ∨
    category F G i = category F G j ∧ tally N b u q z i < tally N b u q z j

def step (F G : Finset α) (h u : ℝ) (i j : α) :=
  if category F G i = category F G j then u else h

def pairEnergy (f : Finset α → ℝ) (y : α → ℝ) (F G : Finset α) :=
  2 * Widths.residual f y F + Widths.residual f y G

def weighted (N : ℕ) (b u h : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (F G : Finset α) (f : Finset α → ℝ) (y : α → ℝ) :=
  8 * mult Z * h * pairEnergy f y F G + u * CountSort.energy (masks N b u q z) f y

theorem category_dot (F G : Finset α) (y : α → ℝ) :
    ∑ i, (category F G i : ℝ) * y i = 2 * ∑ i ∈ F, y i + ∑ i ∈ G, y i := by
  simp only [category, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib]
  rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter, univ_inter,
    univ_inter, mul_sum]

theorem weighted_eq (N : ℕ) (b u h : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (F G : Finset α) (f : Finset α → ℝ) (y : α → ℝ) :
    weighted N b u h q z F G f y =
      8 * mult Z * h * (2 * f F + f G) + u * (∑ w, f (masks N b u q z w)) -
        ∑ i, priority N b u h q z F G i * y i := by
  rw [weighted, pairEnergy, Widths.residual, Widths.residual, CountSort.energy_eq]
  simp only [priority, add_mul, sum_add_distrib,mul_assoc, ← mul_sum, tally]
  rw [category_dot]
  ring

omit [DecidableEq α] in
theorem weighted_nonneg (hu : 0 ≤ u) (hh : 0 ≤ h)
    {f : Finset α → ℝ} {y : α → ℝ} (hy : IsBase f y) :
    0 ≤ weighted N b u h q z F G f y := by
  have hm : 0 ≤ mult Z := Nat.cast_nonneg _
  exact add_nonneg (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg zero_le_two (residual_nonneg hy _)) (residual_nonneg hy _)))
    (mul_nonneg hu (CountSort.energy_nonneg _ hy))

namespace Tracks

variable [Nonempty Z] (t : Tracks N a b u q z)
  (hh : u ≤ h) (hq : ∀ i j, q i - q j ≤ 2*h)
include t hh hq

theorem priority_gap (F G : Finset α) (i j : α) :
    |priority N b u h q z F G i - priority N b u h q z F G j| ≤ 30 * mult Z * h := by
  have h₁ : (category F G i : ℝ) ≤ 3 := by exact_mod_cast category_bound F G i
  have h₂ : (category F G j : ℝ) ≤ 3 := by exact_mod_cast category_bound F G j
  have hm := zero_le_one.trans (mult_ge Z)
  have hh' := t.positive.le.trans hh
  have hc := t.count_diameter hh hq i j
  have hmul : 0 ≤ mult Z * h := mul_nonneg hm hh'
  rw [priority,priority,abs_le]
  have hu := t.positive.le
  constructor <;> linarith only [hc,
    mul_le_mul_of_nonneg_left h₁ hmul,mul_le_mul_of_nonneg_left h₂ hmul,
    mul_nonneg hmul (Nat.cast_nonneg (category F G i)),
    mul_nonneg hmul (Nat.cast_nonneg (category F G j)),
    mul_le_mul_of_nonneg_left (le_abs_self ((tally N b u q z i:ℝ)-tally N b u q z j)) hu,
    mul_le_mul_of_nonneg_left (neg_le_abs ((tally N b u q z i:ℝ)-tally N b u q z j)) hu]

theorem merge_gain {i j : α} (hinv : invertedPair N b u q z F G i j) :
    step F G h u i j ≤ priority N b u h q z F G j - priority N b u h q z F G i ∧
    u * (|(tally N b u q z i:ℝ) - tally N b u q z j| + 2) ≤
      8 * mult Z * (priority N b u h q z F G j - priority N b u h q z F G i) := by
  have hu := t.positive.le
  have hp := t.positive.le.trans hh
  have hm := mult_ge Z
  have hn := le_mul_of_one_le_left hp hm
  rw [step, priority, priority]
  rcases hinv with hi | ⟨hi,hj⟩
  · rw [ite_eq_right hi.ne]
    have hi' : (category F G i : ℝ) + 1 ≤ (category F G j : ℝ) := by exact_mod_cast hi
    have ht := t.count_diameter hh hq i j
    have hgain : h ≤ 8 * mult Z * h * (category F G j:ℝ) + u * tally N b u q z j -
        (8 * mult Z * h * (category F G i:ℝ) + u * tally N b u q z i) := by
      linarith only [hn,hp,ht,mul_le_mul_of_nonneg_left hi' (hp.trans hn),
        mul_le_mul_of_nonneg_left (le_abs_self
          ((tally N b u q z i:ℝ)-tally N b u q z j)) hu]
    refine ⟨hgain, ?_⟩
    linarith only [hh,hn,ht,mul_le_mul_of_nonneg_left hgain (zero_le_one.trans hm)]
  · rw [ite_eq_left hi, hi, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hj.le))]
    have hj' : (tally N b u q z i:ℝ)+1 ≤ (tally N b u q z j:ℝ) := by exact_mod_cast hj
    have hgain := mul_le_mul_of_nonneg_left hj' hu
    have hd : 0 ≤ u * (tally N b u q z j:ℝ) - u * (tally N b u q z i:ℝ) := by
      linarith only [hgain,hu]
    constructor <;> linarith only [hgain,hu,le_mul_of_one_le_left hd hm]

omit hh in
theorem merge_span {i j : α} (horig : q j ≤ q i)
    (hinv : invertedPair N b u q z F G i j) :
    |q i-q j| ≤ 2 * step F G h u i j := by
  rw [abs_of_nonneg (sub_nonneg.mpr horig),step]
  rcases hinv with hi | ⟨hi,hj⟩
  · rw [ite_eq_right hi.ne]; exact hq i j
  · rw [ite_eq_left hi]
    linarith only [t.inverted hj.le,t.positive]

end Tracks
end
end SFM.BaseField.Slots
