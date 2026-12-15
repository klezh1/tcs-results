module

public import SFM.SlabSlack
public import SFM.Budget

/-!
# Primary exposure across a finite family of windows

Each grid fold has ordinary rectangle integral `b` in a retained
window. The activated rectangle has measured mass `M` and public
activation probability `p`. Omitted windows are paid by the slab
budget. Taking a sum directly over families avoids exchanging a
posterior expectation with a maximum.
-/

@[expose] public section

namespace SFM.BaseField

open Finset SlabSlack

noncomputable section

variable {Ω W F : Type*} [Fintype W] [Fintype F]

/-- Activation mass in a single family at scale `h`. -/
def exposed (h : ℝ) (p : W → ℝ) (M : W → Ω → ℝ) (o : Ω) :=
  2 * h * ∑ w, p w * M w o

theorem exposed_eq (h : ℝ) (p : W → ℝ) (M : W → Ω → ℝ) (o : Ω) :
    exposed h p M o = ∑ w, 2 * h * p w * M w o := by
  simp only [exposed, mul_sum, mul_assoc]

theorem exposed_le (h : ℝ) (p : W → ℝ) (M b : W → Ω → ℝ) {o : Ω}
    (hr : ∀ w, 2 * h * p w * M w o ≤ b w o) :
    exposed h p M o ≤ ∑ w, b w o := by
  rw [exposed_eq]
  exact sum_le_sum fun w _ => hr w

theorem integral_le (h : ℝ) (p : W → ℝ) (M b : W → Ω → ℝ) {o : Ω}
    (hr : ∀ w, b w o / 2 ≤ 2 * h * p w * M w o) :
    (∑ w, b w o) ≤ 2 * exposed h p M o := by
  rw [exposed_eq, mul_sum]
  exact sum_le_sum fun w _ => by linarith only [hr w]

theorem nav_sum (ν : Law Ω) (θ : Ω → ℝ) (B : F → Ω → ℝ) :
    ν.nav θ (fun o => ∑ i, B i o) = ∑ i, ν.nav θ (B i) := by
  simp only [Law.nav, Slab.scaledMean, div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm]

/-- Sum the one- and two-sided pressure estimates. The two small
coefficients have separate origins. One pays for all retained families
and their rounding loss. The other pays for the short omitted windows.
In particular, an empty family type is allowed. -/
theorem exposure_bound (s : Budget.Scale) (ν : Law Ω)
    {θ J₀ slab omitted : Ω → ℝ} (h : F → ℝ) (p : F → W → ℝ)
    (M b : F → W → Ω → ℝ) {Λ C D : ℝ}
    (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (hslab : ∀ o ∈ ν.support, 0 ≤ slab o)
    (hΛ : 0 ≤ Λ)
    (hsplit : ∀ o ∈ ν.support, J₀ o = (∑ i, ∑ w, b i w o) + omitted o)
    (hr : ∀ o ∈ ν.support, ∀ i w, b i w o / 2 ≤ 2 * h i * p i w * M i w o)
    (homit : ∀ o ∈ ν.support, omitted o ≤ D * s.p (-320) * slab o)
    (hC : 2 * (Fintype.card F : ℝ) * C ≤ s.p 1)
    (hD : D ≤ s.p 1)
    (hpressure : ∀ i, ν.nav θ (exposed (h i) (p i) (M i)) ≤ C * s.p (-128) * Λ) :
    ν.nav θ J₀ ≤ s.p (-127) * Λ + s.p (-319) * ν.nav θ slab := by
  let B i := exposed (h i) (p i) (M i)
  have hpoint (o : Ω) (ho : o ∈ ν.support) :
      J₀ o ≤ 2 * (∑ i, B i o) + D * s.p (-320) * slab o := by
    rw [hsplit o ho, mul_sum]
    exact add_le_add (sum_le_sum fun i _ =>
      integral_le (h i) (p i) (M i) (b i) (hr o ho i)) (homit o ho)
  have hA := ν.nav_mono hθ hpoint
  rw [Law.nav_add, Law.nav_mul, nav_sum, Law.nav_mul] at hA
  apply hA.trans
  apply add_le_add
  · calc
      _ ≤ 2 * ∑ _ : F, C * s.p (-128) * Λ := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hpressure i) zero_le_two
      _ = (2 * (Fintype.card F : ℝ) * C) * s.p (-128) * Λ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ s.p 1 * s.p (-128) * Λ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (s.nn _)) hΛ
      _ = _ := by rw [s.mul]; rfl
  · have h := mul_le_mul_of_nonneg_right hD (s.nn (-320))
    rw [s.mul] at h
    exact mul_le_mul_of_nonneg_right h (ν.nav_nonneg hθ hslab)

end
end SFM.BaseField
