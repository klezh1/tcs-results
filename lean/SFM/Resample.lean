module

public import SFM.Core

/-!
Revealing a finite transcript gives a partition of a finite probability
space. The states may include auxiliary randomness and the law may be
conditional on a retained event. A new draw from the same transcript
fiber has the original law after averaging over transcripts.

The coefficient of a hidden field need only be nearly constant on
each positive fiber. Replacing the field by its conditional mean
then has a controlled cost. This estimate also covers a nearly
constant scalar weight multiplying a bounded statistic.
-/

@[expose] public section

namespace SFM.Resample

open Finset
open scoped Classical

noncomputable section

/-! ## Reading normalized coefficients from affine comparisons -/

/-- Two numbers in the range of an evenly spaced grid that give the same
comparison at every grid point differ by at most one step. -/
theorem grid_oscillation {x y a δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ)
    (hx : a ≤ x) (hy : a ≤ y) (hx' : x ≤ a + m * δ) (hy' : y ≤ a + m * δ)
    (hs : ∀ j : ℕ, j ≤ m → (x ≤ a + j * δ ↔ y ≤ a + j * δ)) :
    |x - y| ≤ δ := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero] at hx' hy'
    rw [hx'.antisymm hx, hy'.antisymm hy, sub_self, abs_zero]
    exact hδ
  | succ m ih =>
    by_cases h : x ≤ a + m * δ
    · exact ih h ((hs m (Nat.le_succ _)).mp h)
        (fun j hj => hs j (Nat.le.step hj))
    · have h' := mt (hs m (Nat.le_succ _)).mpr h
      rw [Nat.cast_succ, add_mul, one_mul] at hx' hy'
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A finite list of comparisons on the unnormalized numerator and denominator
controls their ratio even for arbitrarily small positive denominators.
The grid points may be chosen rational. -/
theorem ratio_grid {u v b c a δ : ℝ} (hb : 0 < b) (hc : 0 < c) (hδ : 0 ≤ δ) (m : ℕ)
    (hu : a * b ≤ u) (hv : a * c ≤ v)
    (hu' : u ≤ (a + m * δ) * b) (hv' : v ≤ (a + m * δ) * c)
    (hs : ∀ j : ℕ, j ≤ m →
      (u - (a + j * δ) * b ≤ 0 ↔ v - (a + j * δ) * c ≤ 0)) :
    |u / b - v / c| ≤ δ := by
  refine grid_oscillation hδ m ((le_div_iff₀ hb).mpr hu) ((le_div_iff₀ hc).mpr hv)
    ((div_le_iff₀ hb).mpr hu') ((div_le_iff₀ hc).mpr hv') ?_
  intro j hj
  simpa only [div_le_iff₀ hb, div_le_iff₀ hc, sub_nonpos] using hs j hj

/-- A product of two normalized readings needs separate grids on its two
factors. Bounds on both factors convert their mesh sizes into additive error. -/
theorem product_oscillation {x x' y y' M N δ ε : ℝ} (hx : |x| ≤ M) (hy : |y'| ≤ N)
    (hd : |x - x'| ≤ δ) (he : |y - y'| ≤ ε) :
    |x * y - x' * y'| ≤ M * ε + δ * N := by
  rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx he (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hd hy (abs_nonneg _) ((abs_nonneg _).trans hd))

/-! ## Finite fiber conditioning -/

variable {Ω I T : Type*} [Fintype Ω]

/-- A finite probability law. Individual states may have mass zero. -/
structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

variable (μ : Law Ω) (τ : Ω → T)

/-- The probability of the transcript seen in state a. -/
def mass (a : Ω) : ℝ := ∑ b with τ b = τ a, μ.p b

/-- Posterior sampling on the observed fiber. A null fiber has zero row. -/
def kernel (a b : Ω) : ℝ :=
  if τ b = τ a then μ.p b / mass μ τ a else 0

/-- Conditional mean of a scalar field at the transcript of state a. -/
def posterior (x : Ω → ℝ) (a : Ω) : ℝ :=
  ∑ b, kernel μ τ a b * x b

theorem mass_pos {a : Ω} (ha : 0 < μ.p a) : 0 < mass μ τ a :=
  ha.trans_le (single_le_sum (f := μ.p) (fun i _ => μ.nonneg i)
    (mem_filter.mpr ⟨mem_univ a, rfl⟩))

theorem kernel_nonneg (a b : Ω) : 0 ≤ kernel μ τ a b := by
  unfold kernel
  split
  · exact div_nonneg (μ.nonneg b) (sum_nonneg (fun i _ => μ.nonneg i))
  · exact le_rfl

theorem posterior_eq (x : Ω → ℝ) (a : Ω) :
    posterior μ τ x a = (∑ b with τ b = τ a, μ.p b * x b) / mass μ τ a := by
  rw [div_eq_mul_inv, sum_mul, sum_filter]
  apply sum_congr rfl
  intro b _
  simp only [kernel]
  split
  · rw [div_eq_mul_inv, mul_right_comm]
  · exact zero_mul _

theorem kernel_total {a : Ω} (ha : 0 < μ.p a) :
    ∑ b, kernel μ τ a b = 1 := by
  have h := posterior_eq μ τ (fun _ => 1) a
  simp only [posterior, mul_one] at h
  exact h.trans (div_self (mass_pos μ τ ha).ne')

theorem detailed_balance (a b : Ω) :
    μ.p a * kernel μ τ a b = μ.p b * kernel μ τ b a := by
  by_cases h : τ b = τ a
  · have he : mass μ τ b = mass μ τ a := by simp only [mass, h]
    rw [kernel, kernel, ite_eq_left h, ite_eq_left h.symm, he, ← mul_div_assoc, ← mul_div_assoc,
      mul_comm (μ.p a)]
  · simp [kernel, h, Ne.symm h]

theorem stationary (b : Ω) :
    ∑ a, μ.p a * kernel μ τ a b = μ.p b := by
  simp_rw [detailed_balance μ τ _ b]
  rw [← mul_sum]
  rcases (μ.nonneg b).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · rw [kernel_total μ τ h, mul_one]

theorem mean_posterior (x : Ω → ℝ) :
    ∑ a, μ.p a * posterior μ τ x a = ∑ b, μ.p b * x b := by
  simp only [posterior, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_mul, stationary]

variable [Fintype I]

/-- Cost of replacing the hidden vector X by the posterior vector given τ. -/
theorem resampling_identity (A X : Ω → I → ℝ) :
    (∑ a, μ.p a * ∑ i, A a i * X a i) -
    (∑ a, μ.p a * ∑ i, A a i * posterior μ τ (fun b => X b i) a) =
    ∑ a, μ.p a * ∑ b, kernel μ τ a b * ∑ i, (A b i - A a i) * X b i := by
  rw [← mean_posterior μ τ (fun b => ∑ i, A b i * X b i), ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← mul_sub]
  apply congrArg (μ.p a * ·)
  simp only [posterior, sub_mul, sum_sub_distrib, mul_sub]
  apply congrArg ((∑ b, kernel μ τ a b * ∑ i, A b i * X b i) - ·)
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

private theorem average_le (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (f : Ω → ℝ) {c : ℝ} (h : ∀ a, 0 < p a → |f a| ≤ c) :
    |∑ a, p a * f a| ≤ c := by
  calc
    _ ≤ ∑ a, p a * c := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [abs_mul, abs_of_nonneg (hp a)]
      rcases (hp a).eq_or_lt with ha | ha
      · rw [← ha, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h a ha) ha.le
    _ = c := by rw [← sum_mul, ht, one_mul]

private theorem dot_le (a x : I → ℝ) {r : ℝ} (h : ∀ i, |x i| ≤ r) :
    |∑ i, a i * x i| ≤ (∑ i, |a i|) * r := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-- Only the oscillation on positive-mass states sharing a transcript matters.
No lower bound on the probability of a transcript is needed. -/
theorem resampling_bound (A X : Ω → I → ℝ) {η r : ℝ} (hr : 0 ≤ r)
    (hosc : ∀ a b, 0 < μ.p a → 0 < μ.p b → τ a = τ b →
      (∑ i, |A a i - A b i|) ≤ η)
    (hx : ∀ a, 0 < μ.p a → ∀ i, |X a i| ≤ r) :
    |(∑ a, μ.p a * ∑ i, A a i * X a i) -
      (∑ a, μ.p a * ∑ i, A a i * posterior μ τ (fun b => X b i) a)| ≤ η * r := by
  rw [resampling_identity]
  refine average_le μ.p μ.nonneg μ.total _ fun a ha => ?_
  refine average_le (kernel μ τ a) (kernel_nonneg μ τ a)
    (kernel_total μ τ ha) _ fun b hb => ?_
  have he : τ b = τ a := by
    by_contra h
    simp [kernel, h] at hb
  have hp : 0 < μ.p b := by
    rcases (μ.nonneg b).eq_or_lt with h | h
    · simp [kernel, he, ← h] at hb
    · exact h
  exact (dot_le (fun i => A b i - A a i) (X b) (hx b hp)).trans
    (mul_le_mul_of_nonneg_right (hosc b a hp ha he) hr)

/-- A rare contrast can be charged at its posterior size times the expected
price norm, even when the individual prices vary across the fiber. -/
theorem posterior_pairing (A X : Ω → I → ℝ) {η r c : ℝ} (hr : 0 ≤ r)
    (hosc : ∀ a b, 0 < μ.p a → 0 < μ.p b → τ a = τ b →
      (∑ i, |A a i - A b i|) ≤ η)
    (hx : ∀ a, 0 < μ.p a → ∀ i, |X a i| ≤ r)
    (hmean : ∀ a, 0 < μ.p a → ∀ i, |posterior μ τ (fun b => X b i) a| ≤ c) :
    |∑ a, μ.p a * ∑ i, A a i * X a i| ≤
      η * r + (∑ a, μ.p a * ∑ i, |A a i|) * c := by
  let Y := fun a i => posterior μ τ (fun b => X b i) a
  let S := ∑ a, μ.p a * ∑ i, A a i * Y a i
  have hS : |S| ≤ (∑ a, μ.p a * ∑ i, |A a i|) * c := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (μ.nonneg a), mul_assoc]
    rcases (μ.nonneg a).eq_or_lt with ha | ha
    · rw [← ha, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (dot_le (A a) (Y a) (hmean a ha)) ha.le
  have h := add_le_add (resampling_bound μ τ A X hr hosc hx) hS
  have ht := abs_sub_le (∑ a, μ.p a * ∑ i, A a i * X a i) S 0
  rw [sub_zero, sub_zero] at ht
  exact ht.trans h

omit [Fintype I] in
/-- A public weight up to error η can be pulled out of the expectation
of a bounded statistic. This includes weights arbitrarily close to zero. -/
theorem weighted_scalar (A X : Ω → ℝ) {η r : ℝ} (hr : 0 ≤ r)
    (hosc : ∀ a b, 0 < μ.p a → 0 < μ.p b → |A a - A b| ≤ η)
    (hx : ∀ a, 0 < μ.p a → |X a| ≤ r) :
    |(∑ a, μ.p a * (A a * X a)) -
        (∑ a, μ.p a * A a) * (∑ a, μ.p a * X a)| ≤ η * r := by
  let u : Ω → Unit := fun _ => ()
  have hu (a : Ω) : posterior μ u X a = ∑ b, μ.p b * X b := by
    rw [posterior_eq]
    simp [u, mass, μ.total]
  have h := resampling_bound μ u (fun a (_ : Unit) => A a) (fun a _ => X a) hr
    (by intro a b ha hb _; simpa using hosc a b ha hb)
    (fun a ha _ => hx a ha)
  simp only [Fintype.sum_unique, hu] at h
  rw [sum_mul]
  simp only [mul_assoc]
  exact h

end

end SFM.Resample
