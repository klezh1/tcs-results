module

public import SFM.TickWitness

/-!
# Hidden coordinates of the clocks

Each signed coordinate is the posterior mean of a fixed function of the
hidden membership bits. On every state the self coordinate equals `D` and
all coordinates lie in the interval from `D` to `D + 3/2`.
-/

@[expose] public section

namespace SFM.Ticks.Frame

open Finset Movement Resample

noncomputable section

variable {ι Ω T : Type*} (X : ι → Ω → Bool) (D : ℝ) (i : ι)

def plusField (a : Ω) (k : ι) : ℝ :=
  D + flag (fun b => X i b ≠ X k b) a +
    (flag (fun b => X i b = true) a - flag (fun b => X k b = true) a) / 2

def minusField (a : Ω) (k : ι) : ℝ :=
  D + flag (fun b => X i b ≠ X k b) a -
    (flag (fun b => X i b = true) a - flag (fun b => X k b = true) a) / 2

theorem plusField_self (a : Ω) : plusField X D i a i = D := by
  simp [plusField, flag]

theorem minusField_self (a : Ω) : minusField X D i a i = D := by
  simp [minusField, flag]

private theorem field_values (a : Ω) (k : ι) :
    (plusField X D i a k = D ∧ minusField X D i a k = D) ∨
    (plusField X D i a k = D + 1 / 2 ∧ minusField X D i a k = D + 3 / 2) ∨
    (plusField X D i a k = D + 3 / 2 ∧ minusField X D i a k = D + 1 / 2) := by
  cases hi : X i a <;> cases hk : X k a <;>
    norm_num [plusField, minusField, flag, hi, hk] <;> ring_nf <;> simp

theorem plusField_lower (a : Ω) (k : ι) : D ≤ plusField X D i a k := by
  rcases field_values X D i a k with h | h | h <;> rw [h.1] <;> linarith

theorem minusField_lower (a : Ω) (k : ι) : D ≤ minusField X D i a k := by
  rcases field_values X D i a k with h | h | h <;> rw [h.2] <;> linarith

theorem plusField_upper (a : Ω) (k : ι) : plusField X D i a k ≤ D + 3 / 2 := by
  rcases field_values X D i a k with h | h | h <;> rw [h.1] <;> linarith

theorem minusField_upper (a : Ω) (k : ι) : minusField X D i a k ≤ D + 3 / 2 := by
  rcases field_values X D i a k with h | h | h <;> rw [h.2] <;> linarith

variable [Fintype Ω]

/-- The positive sign as an affine function of the posterior weights. -/
theorem mean_tplus (k : ι) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) :
    ∑ a, w a * plusField X D i a k = (ofWeights X w hw).tplus D i k := by
  rw [tplus, ofWeights_contrast]
  simp only [plusField, ofWeights, gap_eq, bit, prob, true_and, mul_add, ← mul_div_assoc,
    mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, ht, one_mul]

/-- The negative sign uses the same disagreement term. -/
theorem mean_tminus (k : ι) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) :
    ∑ a, w a * minusField X D i a k = (ofWeights X w hw).tminus D i k := by
  rw [tminus, ofWeights_contrast]
  simp only [minusField, ofWeights, gap_eq, bit, prob, true_and, mul_add, ← mul_div_assoc,
    mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, ht, one_mul]

theorem posterior_tplus (μ : Law Ω) (τ : Ω → T) {a : Ω} (ha : 0 < μ.p a) :
    (fun k => posterior μ τ (fun b => plusField X D i b k) a) =
      (ofWeights X (kernel μ τ a) (kernel_nonneg μ τ a)).tplus D i := by
  funext k
  exact mean_tplus X D i k _ (kernel_nonneg μ τ a) (kernel_total μ τ ha)

theorem posterior_tminus (μ : Law Ω) (τ : Ω → T) {a : Ω} (ha : 0 < μ.p a) :
    (fun k => posterior μ τ (fun b => minusField X D i b k) a) =
      (ofWeights X (kernel μ τ a) (kernel_nonneg μ τ a)).tminus D i := by
  funext k
  exact mean_tminus X D i k _ (kernel_nonneg μ τ a) (kernel_total μ τ ha)

end

end SFM.Ticks.Frame
