module

public import SFM.Ticks

/-!
# Two orientations in the same probability row

Use weights proportional to the inverse s-th power of the product of the
two positive coordinates. This gives one neighbor distribution for both
signs. An exact finite identity pays simultaneously for moving the law
and for the two multiplicative deviations.
-/

@[expose] public section
namespace SFM.Ticks
open Finset Real Movement
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] {s : ℕ} {p q u v : ι → ℝ}

def row (s : ℕ) (p q : ι → ℝ) := weight s (fun i => p i * q i)

def phi (s : ℕ) (p q : ι → ℝ) := value s (fun i => p i * q i)

def tangent (s : ℕ) (p q u v : ι → ℝ) :=
  (s : ℝ) * ∑ i, row s p q i * ((u i - p i) / p i + (v i - q i) / q i)

def excess (s : ℕ) (p q u v : ι → ℝ) :=
  phi s u v - phi s p q + tangent s p q u v

def costAt (s : ℕ) (p q u v : ι → ℝ) (i : ι) :=
  divergence (row s u v i) (row s p q i) +
    (s : ℝ) * row s p q i * (scalar (u i / p i) + scalar (v i / q i))

theorem row_pos (s : ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (i : ι) :
    0 < row s p q i :=
  weight_pos s (t := fun j => p j * q j) (fun j => mul_pos (hp j) (hq j)) i

theorem row_total [Nonempty ι] (s : ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∑ i, row s p q i = 1 :=
  weight_total s (t := fun j => p j * q j) (fun j => mul_pos (hp j) (hq j))

theorem log_row (s : ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (i : ι) :
    log (row s p q i) = -(s : ℝ) * (log (p i) + log (q i)) - phi s p q := by
  have : Nonempty ι := ⟨i⟩
  have hz := Z_pos s (t := fun j => p j * q j) (fun j => mul_pos (hp j) (hq j))
  rw [row, weight, log_div (inv_ne_zero (pow_ne_zero _ (mul_pos (hp i) (hq i)).ne')) hz.ne',
    log_inv, log_pow, log_mul (hp i).ne' (hq i).ne', neg_mul]
  rfl

private theorem expand (s : ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : ι) :
    costAt s p q u v i =
      row s p q i * (phi s u v - phi s p q) +
      (s : ℝ) * (row s p q i * ((u i - p i) / p i + (v i - q i) / q i)) -
        row s p q i + row s u v i := by
  rw [costAt, divergence, log_row s hp hq, log_row s hu hv, scalar, scalar,
    log_div (hu i).ne' (hp i).ne', log_div (hv i).ne' (hq i).ne',
    sub_div, sub_div, div_self (hp i).ne', div_self (hq i).ne']
  ring

/-- Exact decomposition for the row at the start of a watch. -/
theorem identity [Nonempty ι] (s : ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∑ i, costAt s p q u v i = excess s p q u v := by
  simp_rw [expand s hp hq hu hv]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    row_total s hp hq, row_total s hu hv, one_mul, sub_add_cancel]
  rfl

theorem scalar_lower {x : ℝ} (hx : 0 < x) :
    (√x - 1)^2 ≤ scalar x := by
  have h := hellinger_le hx.le (q := 1) zero_le_one (fun e => (hx.ne' e).elim)
  rw [Real.sqrt_one, divergence, log_one] at h
  unfold scalar
  linarith

theorem scalar_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ scalar x :=
  (sq_nonneg _).trans (scalar_lower hx)

theorem scalar_large {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (ha' : a ≤ 1)
    (h : a < |x - 1|) : a ^ 2 ≤ 9 * scalar x := by
  have hh : a / 3 ≤ |√x - 1| := by
    by_contra! hb
    obtain ⟨h1,h2⟩ := abs_lt.mp hb
    have h3 := Real.sqrt_nonneg x
    have h4 := Real.sq_sqrt hx.le
    rcases lt_abs.mp h with e|e
    · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')]
    · nlinarith
  have hz := pow_le_pow_left₀ (show (0:ℝ) ≤ a / 3 by linarith) hh 2
  rw [sq_abs] at hz
  nlinarith [scalar_lower hx]

theorem charge_lower (s : ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : ι) :
    (√(row s p q i) - √(row s u v i))^2 +
      (s : ℝ) * row s p q i * (scalar (u i / p i) + scalar (v i / q i)) ≤
        costAt s p q u v i := by
  exact add_le_add (hellinger_le (row_pos s hu hv i).le (row_pos s hp hq i).le
    (fun e => ((row_pos s hu hv i).ne' e).elim)) (le_refl _)

theorem costAt_nonneg (s : ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : ι) : 0 ≤ costAt s p q u v i :=
  le_trans (add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (row_pos s hp hq i).le)
      (add_nonneg (scalar_nonneg (div_pos (hu i) (hp i)))
        (scalar_nonneg (div_pos (hv i) (hq i)))))) (charge_lower s hp hq hu hv i)

theorem excess_nonneg [Nonempty ι] (s : ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) : 0 ≤ excess s p q u v := by
  rw [← identity s hp hq hu hv]
  exact sum_nonneg fun i _ => costAt_nonneg s hp hq hu hv i

def Close (a : ℝ) (p q u v : ι → ℝ) (i : ι) : Prop :=
  |u i / p i - 1| ≤ a ∧ |v i / q i - 1| ≤ a

theorem bad_charge {a : ℝ} (hs : 1 ≤ s) (ha : 0 < a) (ha' : a ≤ 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {i : ι} (h : ¬ Close a p q u v i) :
    a ^ 2 * row s p q i ≤ 9 * costAt s p q u v i := by
  have h₁ := div_pos (hu i) (hp i)
  have h₂ := div_pos (hv i) (hq i)
  have hm : a ^ 2 ≤ 9 * (scalar (u i / p i) + scalar (v i / q i)) := by
    by_cases h' : |u i / p i - 1| ≤ a
    · have e : a < |v i / q i - 1| := lt_of_not_ge (fun h'' => h ⟨h', h''⟩)
      linarith [scalar_large h₂ ha ha' e, scalar_nonneg h₁]
    · linarith [scalar_large h₁ ha ha' (lt_of_not_ge h'), scalar_nonneg h₂]
  have h₃ : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h₄ := mul_le_mul_of_nonneg_right hm (row_pos s hp hq i).le
  have h₅ := mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (row_pos s hp hq i).le (add_nonneg (scalar_nonneg h₁) (scalar_nonneg h₂)))
  linarith only [h₄, h₅, charge_lower s hp hq hu hv i,
    sq_nonneg (√(row s p q i) - √(row s u v i))]

theorem change_law (s : ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : ι) :
    row s u v i ≤ 2 * row s p q i + 2 * costAt s p q u v i := by
  have h := charge_lower s hp hq hu hv i
  have h₁ := mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (row_pos s hp hq i).le)
    (add_nonneg (scalar_nonneg (div_pos (hu i) (hp i))) (scalar_nonneg (div_pos (hv i) (hq i))))
  linarith only [h, h₁, sq_nonneg (2 * √(row s p q i) - √(row s u v i)),
    sq_sqrt (row_pos s hp hq i).le, sq_sqrt (row_pos s hu hv i).le]

variable [Nonempty ι]

/-- All but a small set of neighbors work at the two times being
compared and at the intermediate time when the labels are close.
The exceptional mass uses the distribution at the intermediate time. -/
theorem three_times {a : ℝ} (hs : 1 ≤ s) (ha : 0 < a) (ha' : a ≤ 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {p₁ q₁ p₂ q₂ p₃ q₃ : ι → ℝ}
    (hp₁ : ∀ i, 0 < p₁ i) (hq₁ : ∀ i, 0 < q₁ i)
    (hp₂ : ∀ i, 0 < p₂ i) (hq₂ : ∀ i, 0 < q₂ i)
    (hp₃ : ∀ i, 0 < p₃ i) (hq₃ : ∀ i, 0 < q₃ i)
    (h₁ : excess s p q p₁ q₁ ≤ a^2 / 2^(16*s))
    (h₂ : excess s p q p₂ q₂ ≤ a^2 / 2^(16*s))
    (h₃ : excess s p q p₃ q₃ ≤ a^2 / 2^(16*s)) :
    ∃ bad : Finset ι, (∑ i ∈ bad, row s p₂ q₂ i) ≤ 56 / 2^(16*s) ∧
      ∀ i, i ∉ bad → Close a p q p₁ q₁ i ∧ Close a p q p₂ q₂ i ∧ Close a p q p₃ q₃ i := by
  let good (i : ι) := Close a p q p₁ q₁ i ∧ Close a p q p₂ q₂ i ∧ Close a p q p₃ q₃ i
  let bad : Finset ι := univ.filter (fun i => ¬ good i)
  refine ⟨bad, ?_, fun i hi => by simpa [bad, good] using hi⟩
  have co (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
      ∑ i ∈ bad, costAt s p q u v i ≤ excess s p q u v := by
    rw [← identity s hp hq hu hv]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => costAt_nonneg s hp hq hu hv i
  have h₄ : (∑ i ∈ bad, a^2 * row s p₂ q₂ i) ≤ ∑ i ∈ bad,
      (18 * costAt s p q p₁ q₁ i + 20 * costAt s p q p₂ q₂ i + 18 * costAt s p q p₃ q₃ i) := by
    apply sum_le_sum
    intro i hi
    have hb := (mem_filter.mp hi).2
    have hi₁ := costAt_nonneg s hp hq hp₁ hq₁ i
    have hi₂ := costAt_nonneg s hp hq hp₂ hq₂ i
    have hi₃ := costAt_nonneg s hp hq hp₃ hq₃ i
    have hbase : a^2 * row s p q i ≤ 9 *
        (costAt s p q p₁ q₁ i + costAt s p q p₂ q₂ i + costAt s p q p₃ q₃ i) := by
      by_cases hx : Close a p q p₁ q₁ i
      · by_cases hy : Close a p q p₂ q₂ i
        · have hz : ¬ Close a p q p₃ q₃ i := fun h => hb ⟨hx, hy, h⟩
          linarith only [hi₁, hi₂, bad_charge hs ha ha' hp hq hp₃ hq₃ hz]
        · linarith only [hi₁, hi₃, bad_charge hs ha ha' hp hq hp₂ hq₂ hy]
      · linarith only [hi₂, hi₃, bad_charge hs ha ha' hp hq hp₁ hq₁ hx]
    have hmove := mul_le_mul_of_nonneg_left (change_law s hp hq hp₂ hq₂ i) (sq_nonneg a)
    have hsm := mul_le_mul_of_nonneg_right (show a ^ 2 ≤ 1 by nlinarith) hi₂
    linarith only [hbase, hmove, hsm]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h₄
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  rw [show a^2 * (56 / 2^(16*s)) = 56 * (a^2 / 2^(16*s)) by ring]
  linarith only [h₄, (co p₁ q₁ hp₁ hq₁).trans h₁, (co p₂ q₂ hp₂ hq₂).trans h₂,
    (co p₃ q₃ hp₃ hq₃).trans h₃]

end
end SFM.Ticks
