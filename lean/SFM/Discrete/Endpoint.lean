module

public import SFM.Discrete.Boxes
public import SFM.Discrete.Cone

/-!
# Spatial and temporal endpoints of the discrete comparison

At time zero the spatial coefficients have absolute value at most `1/N`.
For the other endpoint, pair opposite times at the same spatial point.
The affine lower bound for the width then cancels its spatial term, leaving
the first absolute moment of time. The cube slack controls that moment.
-/

@[expose] public section

namespace SFM.Discrete

open Finset Widths Lovasz Sphere

variable {α ι : Type*} [Fintype ι]

private theorem negate_span (R : ℕ) (g : ℤ → ℝ) :
    ∑ t ∈ span R, g (-t) = ∑ t ∈ span R, g t := by
  refine sum_bij (fun t _ => -t) ?_ ?_ ?_ ?_
  · intro t ht
    simpa only [mem_span, abs_neg] using ht
  · intro _ _ _ _ h
    exact neg_injective h
  · intro t ht
    exact ⟨-t, by simpa only [mem_span, abs_neg] using ht, neg_neg t⟩
  · intro _ _
    rfl

variable [Nonempty ι]

/-- A pairwise lower bound at opposite times integrates using just the mass
and first moment on each time line. -/
private theorem time_line_bound (R : ℕ) (z : ι → ℤ) (H : ℤ → ℝ)
    {b m : ℝ} (hb : b ≤ 0)
    (hpair : ∀ t : ℤ, 2 * (b + |(t : ℝ)| * m) ≤ H t + H (-t)) :
    2 * (speed ι : ℝ) * b + 2 * cone R 0 z * m ≤ ∑ t ∈ span R, weight R t z * H t := by
  have hreindex : (∑ t ∈ span R, weight R t z * H (-t)) =
      ∑ t ∈ span R, weight R t z * H t := by
    simpa only [weight_neg] using negate_span R (fun t => weight R t z * H t)
  have hp : (∑ t ∈ span R, weight R t z * (2 * (b + |(t : ℝ)| * m))) ≤
      ∑ t ∈ span R, weight R t z * (H t + H (-t)) :=
    sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpair t) (weight_nonneg R t z)
  have hl : (∑ t ∈ span R, weight R t z * (2 * (b + |(t : ℝ)| * m))) =
      2 * ((∑ t ∈ span R, weight R t z) * b +
        (∑ t ∈ span R, weight R t z * |(t : ℝ)|) * m) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hl, weight_moment] at hp
  simp_rw [mul_add, sum_add_distrib] at hp
  rw [hreindex] at hp
  linarith only [hp, mul_le_mul_of_nonpos_right (weight_mass R z) hb]

private theorem radius_pos {R : ℕ} (hR : 2 * Fintype.card ι ≤ R) : 0 < (R : ℝ) :=
  Nat.cast_pos.mpr ((Nat.mul_pos (by decide) Fintype.card_pos).trans_le hR)

variable [DecidableEq ι]

private theorem slack_scale {R : ℕ} (hR : 2 * Fintype.card ι ≤ R) :
    ((cube ι R).card : ℝ) * (2 * (speed ι : ℝ)) * 4 ≤
      2 * (∑ z ∈ cube ι R, cone R 0 z) *
        (64 * (Fintype.card ι : ℝ) ^ 3 / ((Fintype.card ι : ℝ) * R)) := by
  have hN : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos hN (radius_pos hR))]
  simp only [speed, Nat.cast_mul, Nat.cast_ofNat]
  have hfactor : 0 ≤ 32 * (Fintype.card ι : ℝ) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (cube_slack hR) hfactor]

variable [Fintype α] [DecidableEq α] {f : Finset α → ℝ}

/-- The time-zero slice is a signed convex combination of the measured
fields, with every coefficient bounded in magnitude by the uniform weight. -/
theorem zero_slice (hf : IsSubmodular f) (he : f ∅ = 0) (q : α → ℝ)
    (ρ : ℝ) (d : α → ℤ) (W : ι → α → ℤ) {R : ℕ} (hR : 2 * Fintype.card ι ≤ R)
    {z : ι → ℤ} (hz : z ∈ cube ι R) :
    centeredWidth f q (score ρ R d W 0 z) ≤
      (∑ a, centeredWidth f q (fun i => ρ * (W a i : ℝ))) / (Fintype.card ι : ℝ) := by
  let N := (Fintype.card ι : ℝ)
  let c := fun a => (z a : ℝ) / (N * R)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNR := mul_pos hN (radius_pos hR)
  have hc (a : ι) : |c a| ≤ N⁻¹ := by
    have ha : |(z a : ℝ)| ≤ R := by exact_mod_cast mem_span.mp (mem_cube.mp hz a)
    unfold c
    rw [abs_div, abs_of_pos hNR, div_le_iff₀ hNR, inv_mul_cancel_left₀ hN.ne']
    exact ha
  have hsum : ∑ a, |c a| ≤ 1 := by
    calc
      _ ≤ ∑ _a : ι, N⁻¹ := sum_le_sum fun a _ => hc a
      _ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  have heq : score ρ R d W 0 z = fun i => ∑ a, c a * (ρ * (W a i : ℝ)) := by
    funext i
    simp only [score, Int.cast_zero, zero_mul, zero_add, c, N]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [heq, div_eq_inv_mul, mul_sum]
  apply (width_signed_sum hf he q univ (fun a i => ρ * (W a i : ℝ)) c hsum).trans
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hc a) (width_nonneg hf he _ _)

omit [DecidableEq ι] [Nonempty ι] [DecidableEq α] in
private theorem paired_bound (q y : α → ℝ) (ρ : ℝ) (d : α → ℤ) (W : ι → α → ℤ)
    (hy : ∀ i, ρ * (d i : ℝ) = 64 * (Fintype.card ι : ℝ) ^ 3 * y i)
    (b : ℝ) (g : α → ℝ) (haff : ∀ x, b + (∑ i, x i * g i) ≤ centeredWidth f q x)
    (R : ℕ) (z : ι → ℤ) (t : ℤ) :
    2 * (b + |(t : ℝ)| * ((64 * (Fintype.card ι : ℝ) ^ 3 /
      ((Fintype.card ι : ℝ) * R)) * (∑ i, y i * g i))) ≤
        centeredWidth f q (score ρ R d W t z) +
        centeredWidth f q (score ρ R d W (-t) z) := by
  let N := (Fintype.card ι : ℝ)
  let k := (64 * N ^ 3 / (N * R)) * (∑ i, y i * g i)
  let s := ∑ i, score ρ R d W 0 z i * g i
  let H := fun t => centeredWidth f q (score ρ R d W t z)
  have hlin (τ : ℤ) : (∑ i, score ρ R d W τ z i * g i) = s + (τ : ℝ) * k := by
    unfold s k
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [score, Int.cast_zero, zero_mul, zero_add, N, div_eq_mul_inv]
    linarith only [congrArg (fun u => (τ : ℝ) *
      ((Fintype.card ι : ℝ) * R)⁻¹ * g i * u) (hy i)]
  have hplus (τ : ℤ) : b + (s + (τ : ℝ) * k) ≤ H τ := by
    rw [← hlin]
    exact haff _
  have hminus (τ : ℤ) : b + -(s + (τ : ℝ) * k) ≤ H τ := by
    have h := haff (-(score ρ R d W τ z))
    simp_rw [Pi.neg_apply, neg_mul, sum_neg_distrib, width_even, hlin] at h
    exact h
  change 2 * (b + |(t : ℝ)| * k) ≤ H t + H (-t)
  rcases le_total 0 (t : ℝ) with ht | ht
  · rw [abs_of_nonneg ht]
    have hm := hminus (-t)
    rw [Int.cast_neg] at hm
    linarith only [hplus t, hm]
  · rw [abs_of_nonpos ht]
    have hp := hplus (-t)
    rw [Int.cast_neg] at hp
    linarith only [hminus t, hp]

/-- The time-weighted budget dominates four times the value at the target,
in units of the common upper bound on the mass of the test weights. -/
theorem integrated_lower (hf : IsSubmodular f) (he : f ∅ = 0) (q y : α → ℝ)
    (ρ : ℝ) (d : α → ℤ) (W : ι → α → ℤ)
    (hy : ∀ i, ρ * (d i : ℝ) = 64 * (Fintype.card ι : ℝ) ^ 3 * y i)
    {R : ℕ} (hR : 2 * Fintype.card ι ≤ R) :
    ((cube ι R).card : ℝ) * (2 * (speed ι : ℝ)) * (4 * centeredWidth f q y) ≤
      ∑ z ∈ cube ι R, ∑ t ∈ span R, weight R t z * centeredWidth f q (score ρ R d W t z) := by
  obtain ⟨b, g, hb, htouch, haff⟩ := supporting_affine hf he q y
  let v := (speed ι : ℝ)
  let N := (Fintype.card ι : ℝ)
  let Q := ((cube ι R).card : ℝ)
  let k := 64 * N ^ 3 / (N * R)
  let L := ∑ i, y i * g i
  have hL : 0 ≤ L := by
    change centeredWidth f q y = b + L at htouch
    linarith only [htouch, hb, width_nonneg hf he q y]
  have hneg : Q * v * b ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (cube_card_pos ι R).le (Nat.cast_nonneg _)) hb
  calc
    _ ≤ Q * (2 * v * b) + 2 * (∑ z ∈ cube ι R, cone R 0 z) * (k * L) := by
      rw [htouch]
      change Q * (2 * v) * (4 * (b + L)) ≤ _
      have h := mul_le_mul_of_nonneg_right (slack_scale hR) hL
      change Q * (2 * v) * 4 * L ≤ 2 * (∑ z ∈ cube ι R, cone R 0 z) * k * L at h
      linarith only [h, hneg]
    _ = ∑ z ∈ cube ι R, (2 * v * b + 2 * cone R 0 z * (k * L)) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro z _
      exact time_line_bound R z _ hb (paired_bound q y ρ d W hy b g haff R z)

end SFM.Discrete
