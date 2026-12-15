module

public import SFM.EpochCountsBirth
import Mathlib.Tactic.Positivity

/-!
# Choosing the pressure regime at a primary contact

The discount has three arms. The linear one controls the regime with
square-root factor below one. The root arm controls larger factors
when both sides move. Above the crossover a sparse side suffices.
-/

@[expose] public section
namespace SFM.BaseField
open Budget EpochCounts
noncomputable section

variable (b : Scale) {a t h L P : ℝ}

def price (a t : ℝ) := a * t + discount b t

/-- Small separation or uniformly small angular coefficient. -/
def Two (a t : ℝ) : Prop := t ≤ b.p (-256512) ∨ a ≤ 2 * b.p (-16000256)

/-- Enlargement for two moving sides. -/
def wide (P t : ℝ) := max 1 (P * b.p 16000000 * Real.sqrt t)

/-- Enlargement for one moving side. -/
def thin := 2 * b.p 15840000

theorem wide_ge (P t : ℝ) : 1 ≤ wide b P t := le_max_left _ _

theorem thin_ge : 1 ≤ thin b := by
  have hu := b.mono (show (0:ℤ) ≤ 15840000 by decide)
  rw [b.pzero] at hu
  unfold thin
  linarith

theorem thin_sq : (thin b) ^ 2 = 4 * b.p 31680000 := by
  rw [thin, mul_pow, sq (b.p _), b.mul]
  norm_num

theorem thin_size {m : ℕ} (hm : m ≤ ⌈b.p 31680000⌉₊) :
    ((m + 1 : ℕ) : ℝ) ≤ (thin b) ^ 2 := by
  have hu := b.mono (show (0:ℤ) ≤ 31680000 by decide)
  rw [b.pzero] at hu
  have hv := Nat.ceil_lt_add_one (b.nn 31680000)
  rw [thin_sq, Nat.cast_add, Nat.cast_one]
  linarith only [hu, hv, Nat.cast_le (α := ℝ) |>.mpr hm]

theorem wide_matching {C r : ℝ} (ht : 0 ≤ t) (hP : 0 ≤ P)
    (hp : 16 * C * r ≤ P ^ 2) (j : ℕ) :
    C * b.n * (4 * (t * 2 ^ j * r)) ≤ (wide b P t) ^ 2 * 2 ^ j / 4 := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ P * b.p 16000000 * Real.sqrt t from
    mul_nonneg (mul_nonneg hP (b.nn _)) (Real.sqrt_nonneg _)) (le_max_right 1 _) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt ht, sq (b.p _), b.mul] at hsq
  change P ^ 2 * b.p 32000000 * t ≤ (wide b P t) ^ 2 at hsq
  rw [b.unit] at hsq
  have hn := zero_le_one.trans b.one_le
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsq (show 0 ≤ (2:ℝ)^j by positivity)) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right hp
    (show 0 ≤ b.n * t * (2:ℝ)^j by positivity)]

theorem price_linear (ha : a ≤ b.p (-15872000)) (ht : 0 ≤ t) :
    price b a t ≤ 2 * b.p (-256) * t := by
  unfold price
  have h1 := mul_le_mul_of_nonneg_right (ha.trans (b.mono
    (show (-15872000 : ℤ) ≤ -256 by decide))) ht
  have h2 : discount b t ≤ b.p (-256) * t := min_le_left _ _
  linarith only [h1, h2]

private theorem price_root (ha : a ≤ b.p (-15872000)) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hu : Two b a t) :
    price b a t ≤ 3 * b.p (-16000256) * Real.sqrt t := by
  have hr := Real.sqrt_nonneg t
  have hd : discount b t ≤ b.p (-16000256) * Real.sqrt t :=
    (min_le_right _ _).trans (min_le_left _ _)
  unfold price
  rcases hu with h₁ | h₂
  · have hs : Real.sqrt t ≤ b.p (-128256) := by
      rw [Real.sqrt_le_iff]
      exact ⟨b.nn _, by rw [sq, b.mul]; exact h₁⟩
    have hc : b.p (-15872000) * Real.sqrt t ≤ b.p (-16000256) :=
      b.combine hs (by decide)
    have hl := mul_le_mul_of_nonneg_right hc hr
    rw [mul_assoc, Real.mul_self_sqrt ht] at hl
    linarith only [mul_le_mul_of_nonneg_right ha ht, hd, hl,
      mul_nonneg (b.nn (-16000256)) hr]
  · have hs : t ≤ Real.sqrt t := (Real.le_sqrt ht ht).mpr (by nlinarith)
    have hlt := mul_le_mul_of_nonneg_left hs (b.nn (-16000256))
    linarith only [mul_le_mul_of_nonneg_right h₂ ht, hd, hlt]

private theorem price_large (ha : a ≤ b.p (-15872000)) (ht : 0 ≤ t)
    (hu : ¬ Two b a t) : price b a t ≤ 2 * b.p (-15872000) * t := by
  have ht₀ : b.p (-256512) ≤ t := le_of_not_ge (fun h => hu (Or.inl h))
  have hs : b.p (-128256) ≤ Real.sqrt t :=
    (Real.le_sqrt (b.nn _) ht).mpr (by rw [sq, b.mul]; exact ht₀)
  have hd : discount b t ≤ b.p (-16000256) * Real.sqrt t :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hlt := mul_le_mul_of_nonneg_left hs (b.nn (-15872000))
  rw [b.mul] at hlt
  change b.p (-16000256) ≤ _ at hlt
  have hl := mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg t)
  rw [mul_assoc, Real.mul_self_sqrt ht] at hl
  unfold price
  linarith only [mul_le_mul_of_nonneg_right ha ht, hd, hl]

theorem wide_cost (ha : a ≤ b.p (-15872000)) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hu : Two b a t) (hP : 1 ≤ P) (hL : 0 ≤ L)
    (hh : h ≤ L * b.p 64 * price b a t) :
    h * wide b P t ≤ 4 * L * P * b.p (-192) * t := by
  have hp := zero_le_one.trans hP
  have hc := mul_nonneg hL (b.nn 64)
  rcases max_choice 1 (P * b.p 16000000 * Real.sqrt t) with h1 | h1 <;>
    rw [wide, h1]
  · rw [mul_one]
    calc
      _ ≤ _ := hh.trans (mul_le_mul_of_nonneg_left (price_linear b ha ht) hc)
      _ = 2 * L * (b.p 64 * b.p (-256)) * t := by ring
      _ ≤ _ := by
        rw [b.mul]
        change 2 * L * b.p (-192) * t ≤ _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by nlinarith : 2 * L ≤ 4 * L * P) (b.nn _)) ht
  · have hpos := mul_nonneg (mul_nonneg hp (b.nn 16000000)) (Real.sqrt_nonneg t)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hh.trans (mul_le_mul_of_nonneg_left (price_root b ha ht ht' hu) hc)) hpos
      _ = 3 * L * P * (b.p 64 * b.p (-16000256) * b.p 16000000) *
          (Real.sqrt t * Real.sqrt t) := by ring
      _ ≤ _ := by
        rw [b.mul, b.mul, Real.mul_self_sqrt ht]
        change 3 * L * P * b.p (-192) * t ≤ _
        gcongr
        · exact b.nn _
        · norm_num

theorem thin_cost (ha : a ≤ b.p (-15872000)) (ht : 0 ≤ t) (hu : ¬ Two b a t)
    (hP : 1 ≤ P) (hL : 0 ≤ L) (hh : h ≤ L * b.p 64 * price b a t) :
    h * thin b ≤ 4 * L * P * b.p (-192) * t := by
  have hc := mul_nonneg hL (b.nn 64)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hh.trans (mul_le_mul_of_nonneg_left (price_large b ha ht hu) hc))
      (zero_le_one.trans (thin_ge b))
    _ = 4 * L * (b.p 64 * b.p (-15872000) * b.p 15840000) * t := by unfold thin; ring
    _ ≤ _ := by
      rw [b.mul, b.mul]
      apply mul_le_mul_of_nonneg_right _ ht
      exact mul_le_mul (le_mul_of_one_le_right (by positivity) hP)
        (b.mono (by decide)) (b.nn _) (by have := zero_le_one.trans hP; positivity)

end
end SFM.BaseField
