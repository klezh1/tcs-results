module

public import SFM.Lovasz
public import Mathlib.Analysis.Real.Sqrt

/-!
# Endpoints of spherical interpolation

This file proves the endpoint estimates for any positive normalized expectation
on the functions used in the comparison. The analytic interpolation inequality
and the moments of spherical measure enter as hypotheses. No construction of
surface measure or differentiation under the integral is used here.
-/

@[expose] public section

namespace SFM.Sphere

open Finset Widths Greedy Lovasz

variable {α ι Ω : Type*}

section Width

variable [Fintype α] [DecidableEq α] {f : Finset α → ℝ}

/-- Two maximizing bases give a global affine lower bound touching the centered
width at the prescribed perturbation. -/
theorem supporting_affine (hf : IsSubmodular f) (he : f ∅ = 0) (q x : α → ℝ) :
    ∃ (b : ℝ) (g : α → ℝ), b ≤ 0 ∧
      centeredWidth f q x = b + (∑ i, x i * g i) ∧
      ∀ y : α → ℝ, b + (∑ i, y i * g i) ≤ centeredWidth f q y := by
  obtain ⟨p, hp, hpx⟩ := (lovasz_isGreatest_base hf he (q + x)).1
  obtain ⟨r, hr, hrx⟩ := (lovasz_isGreatest_base hf he (q - x)).1
  let b := (∑ i, q i * p i) + (∑ i, q i * r i) - 2 * lovasz f q
  let g := fun i => p i - r i
  have hlin (y : α → ℝ) : b + (∑ i, y i * g i) =
      (∑ i, (q + y) i * p i) + (∑ i, (q - y) i * r i) - 2 * lovasz f q := by
    dsimp [b, g]
    simp_rw [mul_sub, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
    ring
  refine ⟨b, g, ?_, ?_, ?_⟩
  · dsimp [b]
    linarith only [dot_le_lovasz hp q, dot_le_lovasz hr q]
  · rw [hlin, centeredWidth, hpx, hrx]
  · intro y
    rw [hlin, centeredWidth]
    exact sub_le_sub (add_le_add (dot_le_lovasz hp _) (dot_le_lovasz hr _)) le_rfl

/-- Signed convex combinations, allowing slack in the coefficient sum. -/
theorem width_signed_sum (hf : IsSubmodular f) (he : f ∅ = 0)
    (q : α → ℝ) (A : Finset ι) (v : ι → α → ℝ) (c : ι → ℝ)
    (hc : ∑ a ∈ A, |c a| ≤ 1) :
    centeredWidth f q (fun i => ∑ a ∈ A, c a * v a i) ≤
      ∑ a ∈ A, |c a| * centeredWidth f q (v a) := by
  obtain ⟨b, g, hb, htouch, haff⟩ := supporting_affine hf he q
    (fun i => ∑ a ∈ A, c a * v a i)
  have hlin : (∑ i, (∑ a ∈ A, c a * v a i) * g i) =
      ∑ a ∈ A, c a * (∑ i, v a i * g i) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  have hterm (a : ι) : |c a| * b + c a * (∑ i, v a i * g i) ≤
      |c a| * centeredWidth f q (v a) := by
    rcases le_total 0 (c a) with ha | ha
    · rw [abs_of_nonneg ha, ← mul_add]
      exact mul_le_mul_of_nonneg_left (haff _) ha
    · have hneg := haff (-v a)
      simp_rw [Pi.neg_apply, neg_mul, sum_neg_distrib, width_even] at hneg
      rw [abs_of_nonpos ha]
      linarith only [mul_le_mul_of_nonneg_left hneg (neg_nonneg.mpr ha)]
  rw [htouch, hlin]
  calc
    _ ≤ (∑ a ∈ A, |c a|) * b + ∑ a ∈ A, c a * (∑ i, v a i * g i) :=
      add_le_add ((one_mul b).symm.le.trans (mul_le_mul_of_nonpos_right hc hb)) le_rfl
    _ ≤ _ := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_le_sum fun a _ => hterm a

end Width

/-- A vector in the unit ball gives coefficients of total absolute mass at
most one after division by the square root of the coordinate count. -/
theorem coefficient_sum (A : Finset ι) (hA : A.Nonempty) (ξ : ι → ℝ)
    (hξ : ∑ a ∈ A, (ξ a) ^ 2 ≤ 1) :
    ∑ a ∈ A, |(√(A.card : ℝ))⁻¹ * ξ a| ≤ 1 := by
  have hN : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun a => |ξ a|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum : ∑ a ∈ A, |ξ a| ≤ √(A.card : ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hN.le]
    exact hcs.trans ((mul_le_mul_of_nonneg_left hξ hN.le).trans_eq (mul_one _))
  have hr := Real.sqrt_pos_of_pos hN
  have hinv := inv_nonneg.mpr hr.le
  simp_rw [abs_mul, abs_of_nonneg hinv]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum hinv).trans_eq (inv_mul_cancel₀ hr.ne')

/-! ### Positive expectations and an absolute moment -/

/-- `Has X x` means that the observable `X` has expectation `x`. The domain can
be restricted to integrable functions. Only finite linearity and order are used. -/
structure Expectation (Ω : Type*) where
  Has : (Ω → ℝ) → ℝ → Prop
  const (c : ℝ) : Has (fun _ => c) c
  add {X Y : Ω → ℝ} {x y : ℝ} :
    Has X x → Has Y y → Has (fun ω => X ω + Y ω) (x + y)
  scale (c : ℝ) {X : Ω → ℝ} {x : ℝ} : Has X x → Has (fun ω => c * X ω) (c * x)
  mono {X Y : Ω → ℝ} {x y : ℝ} : Has X x → Has Y y → (∀ ω, X ω ≤ Y ω) → x ≤ y

/-- In particular, normalized finite weighted sums have this interface. -/
def finiteExpectation (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ ω ∈ S, 0 ≤ p ω)
    (ht : ∑ ω ∈ S, p ω = 1) : Expectation Ω where
  Has X x := (∑ ω ∈ S, p ω * X ω) = x
  const c := by rw [← sum_mul, ht, one_mul]
  add := by
    rintro X Y x y rfl rfl
    simp_rw [mul_add, sum_add_distrib]
  scale := by
    rintro c X x rfl
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  mono := by
    rintro X Y x y rfl rfl h
    exact sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h ω) (hp ω hω)

theorem Expectation.sum (E : Expectation Ω) (A : Finset ι)
    (X : ι → Ω → ℝ) (x : ι → ℝ) (h : ∀ a ∈ A, E.Has (X a) (x a)) :
    E.Has (fun ω => ∑ a ∈ A, X a ω) (∑ a ∈ A, x a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using E.const 0
  | @insert a A ha ih =>
    simp only [sum_insert ha]
    exact E.add (h a (mem_insert_self _ _)) (ih fun b hb => h b (mem_insert_of_mem hb))

private theorem moment_polynomial {N : ℝ} (hN : 0 ≤ N) (x : ℝ) :
    27 * N * x ^ 2 + (-4 * N ^ 2) * x ^ 4 ≤ (27 * √N) * |x| := by
  let u := √N * |x|
  have hu : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hsq : u ^ 2 = N * x ^ 2 := by
    unfold u
    rw [mul_pow, Real.sq_sqrt hN, sq_abs]
  have hfour : u ^ 4 = N ^ 2 * x ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hsq]
    ring
  have hpoly : 0 ≤ u * (2 * u - 3) ^ 2 * (u + 3) :=
    mul_nonneg (mul_nonneg hu (sq_nonneg _)) (by linarith only [hu])
  calc
    _ = 27 * u ^ 2 - 4 * u ^ 4 := by rw [hsq, hfour]; ring
    _ ≤ 27 * u := by linarith only [hpoly]
    _ = _ := by unfold u; ring

/-- The second and fourth moments suffice to control the target coefficient.
Multiplying through by powers of the ambient dimension avoids division. -/
theorem absolute_moment (E : Expectation Ω) (η : Ω → ℝ) {N m t u : ℝ} (hN : 1 ≤ N)
    (hm : E.Has (fun ω => |η ω|) m) (ht : E.Has (fun ω => (η ω) ^ 2) t)
    (hu : E.Has (fun ω => (η ω) ^ 4) u) (h2 : (N + 1) * t = 1)
    (h4 : (N + 1) ^ 2 * u ≤ 3) :
    1 ≤ (3 * √N) * m := by
  have hp := E.mono (E.add (E.scale (27 * N) ht) (E.scale (-4 * N ^ 2) hu))
    (E.scale (27 * √N) hm) (fun ω => moment_polynomial (zero_le_one.trans hN) (η ω))
  have hlow : 9 ≤ 27 * N * t + (-4 * N ^ 2) * u := by
    have hpos : 0 < N + 1 := by linarith only [hN]
    apply le_of_mul_le_mul_left _ (mul_pos hpos hpos)
    have ht' := congrArg (fun a => 27 * N * (N + 1) * a) h2
    have hu' := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * N ^ 2 by
      linarith only [sq_nonneg N])
    linarith only [ht', hu', hN, sq_nonneg N]
  linarith only [hlow, hp]

private theorem coefficient_bound {N : ℝ} (hN : 0 ≤ N) (x : ℝ) :
    2 * N * |(√N)⁻¹ * x| ≤ N * x ^ 2 + 1 := by
  have hsq : (√N * |x|) ^ 2 = N * x ^ 2 := by rw [mul_pow, Real.sq_sqrt hN, sq_abs]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_assoc,
    mul_assoc 2 N, ← div_eq_mul_inv, Real.div_sqrt]
  linarith only [sq_nonneg (√N * |x| - 1), hsq]

variable [Fintype α] [DecidableEq α] {f : Finset α → ℝ}

/-- The coordinate endpoint is bounded pointwise. No distributional assumptions
on the first coordinates of a sphere point are needed. -/
theorem probe_bound (hf : IsSubmodular f) (he : f ∅ = 0)
    (q : α → ℝ) (A : Finset ι) (hA : A.Nonempty) (v : ι → α → ℝ) (ξ : ι → ℝ)
    (hξ : ∑ a ∈ A, (ξ a) ^ 2 ≤ 1) :
    centeredWidth f q (fun i => ∑ a ∈ A, (√(A.card : ℝ))⁻¹ * ξ a * v a i) ≤
      ∑ a ∈ A, centeredWidth f q (v a) := by
  have hc := coefficient_sum A hA ξ hξ
  apply (width_signed_sum hf he q A v _ hc).trans
  apply sum_le_sum
  intro a ha
  exact mul_le_of_le_one_left (width_nonneg hf he _ _)
    ((single_le_sum (fun b _ => abs_nonneg ((√(A.card : ℝ))⁻¹ * ξ b)) ha).trans hc)

/-- The expected budget is at most the average of the measured widths.
For the first coordinates we use only the bound on each second moment. -/
theorem probe_mean_bound (hf : IsSubmodular f) (he : f ∅ = 0)
    (q : α → ℝ) (A : Finset ι) (hA : A.Nonempty) (v : ι → α → ℝ)
    (E : Expectation Ω) (ξ : Ω → ι → ℝ) (hξ : ∀ ω, ∑ a ∈ A, (ξ ω a) ^ 2 ≤ 1)
    {t R : ℝ} (ht : ∀ a ∈ A, E.Has (fun ω => (ξ ω a) ^ 2) t)
    (h2 : (A.card : ℝ) * t ≤ 1)
    (hR : E.Has (fun ω => centeredWidth f q
      (fun i => ∑ a ∈ A, (√(A.card : ℝ))⁻¹ * ξ ω a * v a i)) R) :
    R ≤ (∑ a ∈ A, centeredWidth f q (v a)) / (A.card : ℝ) := by
  let N := (A.card : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (card_pos.mpr hA)
  let K := fun a => centeredWidth f q (v a)
  have hk (a : ι) : 0 ≤ K a := width_nonneg hf he _ _
  have hbudget := E.sum A (fun a ω => K a * (N * (ξ ω a) ^ 2 + 1))
    (fun a => K a * (N * t + 1))
    (fun a ha => E.scale _ (E.add (E.scale _ (ht a ha)) (E.const 1)))
  have hpoint (ω : Ω) :
      2 * N * centeredWidth f q (fun i => ∑ a ∈ A, (√N)⁻¹ * ξ ω a * v a i) ≤
        ∑ a ∈ A, K a * (N * (ξ ω a) ^ 2 + 1) := by
    have hc := coefficient_sum A hA (ξ ω) (hξ ω)
    apply (mul_le_mul_of_nonneg_left (width_signed_sum hf he q A v _ hc)
      (mul_nonneg (show (0 : ℝ) ≤ 2 from two_pos.le) hN.le)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rw [← mul_assoc, mul_comm (K a)]
    exact mul_le_mul_of_nonneg_right (coefficient_bound hN.le (ξ ω a)) (hk a)
  have htotal : 2 * N * R ≤ 2 * ∑ a ∈ A, K a := by
    apply (E.mono (E.scale _ hR) hbudget hpoint).trans
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rw [mul_comm (K a)]
    exact mul_le_mul_of_nonneg_right (by change N * t + 1 ≤ 2; linarith only [h2]) (hk a)
  apply (le_div_iff₀ hN).mpr
  change R * N ≤ ∑ a ∈ A, K a
  linarith only [htotal]

/-- The target endpoint. Evenness handles both signs, and a supporting affine
function proves Jensen's inequality without any assumptions on a density. -/
theorem target_bound (hf : IsSubmodular f) (he : f ∅ = 0) (q u : α → ℝ)
    (E : Expectation Ω) (η : Ω → ℝ) {m s L : ℝ}
    (hm : E.Has (fun ω => |η ω|) m) (hs : 1 ≤ s * m)
    (hL : E.Has (fun ω => centeredWidth f q ((s * η ω) • u)) L) :
    centeredWidth f q u ≤ L := by
  obtain ⟨b, g, hb, htouch, haff⟩ := supporting_affine hf he q u
  let z := ∑ i, u i * g i
  change centeredWidth f q u = b + z at htouch
  have hz : 0 ≤ z := by linarith only [htouch, hb, width_nonneg hf he q u]
  have hpoint (ω : Ω) : b + (s * z) * |η ω| ≤ centeredWidth f q ((s * η ω) • u) := by
    have hsign : centeredWidth f q ((s * |η ω|) • u) =
        centeredWidth f q ((s * η ω) • u) := by
      rcases le_total 0 (η ω) with h | h
      · rw [abs_of_nonneg h]
      · have hneg : (s * -η ω) • u = -((s * η ω) • u) := by
          funext i
          simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg, neg_mul]
        rw [abs_of_nonpos h, hneg, width_even]
    rw [← hsign]
    apply le_trans _ (haff _)
    have hsum : (∑ i, ((s * |η ω|) • u) i * g i) = (s * |η ω|) * z := by
      unfold z
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hsum, mul_right_comm s z]
  have hmean := E.mono (E.add (E.const b) (E.scale (s * z) hm)) hL hpoint
  linarith only [hmean, htouch, mul_le_mul_of_nonneg_right hs hz]

/-- Conditional endpoint theorem. The two displayed expectations are related
by the analytic interpolation step. The first coordinates lie in the unit ball,
and the last has the stated second and fourth moment bounds. -/
theorem endpoints (hf : IsSubmodular f) (he : f ∅ = 0) (q u : α → ℝ)
    (A : Finset ι) (hA : A.Nonempty) (v : ι → α → ℝ)
    (E : Expectation Ω) (ξ : Ω → ι → ℝ) (η : Ω → ℝ)
    (hξ : ∀ ω, ∑ a ∈ A, (ξ ω a) ^ 2 ≤ 1)
    {m t z L R : ℝ} (hm : E.Has (fun ω => |η ω|) m)
    (ht : E.Has (fun ω => (η ω) ^ 2) t) (hz : E.Has (fun ω => (η ω) ^ 4) z)
    (h2 : ((A.card : ℝ) + 1) * t = 1) (h4 : ((A.card : ℝ) + 1) ^ 2 * z ≤ 3)
    (hL : E.Has (fun ω => centeredWidth f q (((3 * √(A.card : ℝ)) * η ω) • u)) L)
    (hR : E.Has (fun ω => centeredWidth f q
      (fun i => ∑ a ∈ A, (√(A.card : ℝ))⁻¹ * ξ ω a * v a i)) R)
    (hcomparison : L ≤ R) :
    centeredWidth f q u ≤ ∑ a ∈ A, centeredWidth f q (v a) := by
  have hN : 1 ≤ (A.card : ℝ) := Nat.one_le_cast.mpr (one_le_card.mpr hA)
  have hscale := absolute_moment E η hN hm ht hz h2 h4
  have htarget := target_bound hf he q u E η hm hscale hL
  have hprobe := E.mono hR (E.const _) fun ω => probe_bound hf he q A hA v (ξ ω) (hξ ω)
  exact htarget.trans (hcomparison.trans hprobe)

/-! ### From the mean Hessian identity to the comparison at a prescribed center -/

/-- The analytic input for the spherical interpolation. For each smoothing
accuracy, take its two endpoint values and the average Hessian over the unit
ball at a mean-value point of the interpolation. The equality is the derivative
identity obtained by integration by parts. This file does not assert existence
of the smoothing, ball average or mean-value point. -/
def MeanHessianIdentity (A : Finset ι) (w : ι → α → ℝ) (x : α → ℝ) (L R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L' R' : ℝ, ∃ H : α → α → ℝ,
    |L' - L| ≤ ε ∧ |R' - R| ≤ ε ∧
    (∀ i j, H i j = H j i) ∧ (∀ i, ∑ j, H i j = 0) ∧
    (∀ i j, i ≠ j → H i j ≤ 0) ∧
    2 * ((A.card : ℝ) + 1) * (R' - L') =
      (∑ a ∈ A, quadratic H (w a)) - quadratic H x

omit [DecidableEq α] in
/-- The finite comparison of quadratic forms and passage to exact endpoints. -/
theorem interpolation (A : Finset ι) (w : ι → α → ℝ) (x : α → ℝ) {L R : ℝ}
    (hd : ∀ i j, (x i - x j) ^ 2 ≤ ∑ a ∈ A, (w a i - w a j) ^ 2)
    (hmean : MeanHessianIdentity A w x L R) :
    L ≤ R := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L', R', H, hl, hr, hs, hrow, ho, heq⟩ := hmean (ε / 2) (half_pos hε)
  have h := sub_nonneg.mpr (hessian_comparison H hs hrow ho A w x hd)
  rw [← heq] at h
  have hp : 0 < 2 * ((A.card : ℝ) + 1) :=
    mul_pos two_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  linarith only [(abs_le.mp hl).1, (abs_le.mp hr).2, nonneg_of_mul_nonneg_right h hp]

omit [Fintype α] [DecidableEq α] in
/-- The exact scaling `1 / (3 C N)` suffices for the quadratic comparison. -/
theorem metric_distances (A : Finset ι) (hA : A.Nonempty) (v : ι → α → ℝ)
    (u : α → ℝ) (D : α → α → ℝ) {C : ℝ} (hC : 1 ≤ C)
    (hD : ∀ i j, D i j ≤ C * A.sup' hA (fun a => |v a i - v a j|))
    (hu : ∀ i j, |u i - u j| ≤ (3 * C * (A.card : ℝ))⁻¹ * D i j) (i j : α) :
    (((3 * √(A.card : ℝ)) • u) i - ((3 * √(A.card : ℝ)) • u) j) ^ 2 ≤
      ∑ a ∈ A, (((√(A.card : ℝ))⁻¹ • v a) i - ((√(A.card : ℝ))⁻¹ • v a) j) ^ 2 := by
  let N := (A.card : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hcoeff : (3 * C * N)⁻¹ * C = (3 * N)⁻¹ := by
    rw [show 3 * C * N = 3 * N * C by ring, mul_inv, inv_mul_cancel_right₀ hc.ne']
  have hd (k l : α) : |u k - u l| ≤ (3 * N)⁻¹ * A.sup' hA (fun a => |v a k - v a l|) := by
    have hp : 0 ≤ (3 * C * N)⁻¹ := inv_nonneg.mpr (mul_pos (mul_pos three_pos hc) hN).le
    have hh := (hu k l).trans (mul_le_mul_of_nonneg_left (hD k l) hp)
    rw [← mul_assoc, hcoeff] at hh
    exact hh
  have hscale : 3 * √N * (3 * N)⁻¹ ≤ (√N)⁻¹ := by
    rw [← div_eq_mul_inv, mul_div_mul_left _ _ (show (3 : ℝ) ≠ 0 from three_pos.ne'),
      Real.sqrt_div_self]
  exact scaled_distances A hA v u (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (mul_nonneg three_pos.le (Real.sqrt_nonneg _)) hscale hd i j

/-- Centered comparison with the improved average budget. The analytic
assumptions are the stated expectations, sphere moment identities and
`MeanHessianIdentity`. All scalar constants and finite inequalities are proved. -/
theorem comparison (hf : IsSubmodular f) (he : f ∅ = 0) (q u : α → ℝ)
    (A : Finset ι) (hA : A.Nonempty) (v : ι → α → ℝ)
    (D : α → α → ℝ) {C : ℝ} (hC : 1 ≤ C)
    (hD : ∀ i j, D i j ≤ C * A.sup' hA (fun a => |v a i - v a j|))
    (hu : ∀ i j, |u i - u j| ≤ (3 * C * (A.card : ℝ))⁻¹ * D i j)
    (E : Expectation Ω) (ξ : Ω → ι → ℝ) (η : Ω → ℝ)
    (hξ : ∀ ω, ∑ a ∈ A, (ξ ω a) ^ 2 ≤ 1)
    {m t z L R : ℝ} (hm : E.Has (fun ω => |η ω|) m)
    (ht : E.Has (fun ω => (η ω) ^ 2) t) (hz : E.Has (fun ω => (η ω) ^ 4) z)
    (hcoord : ∀ a ∈ A, E.Has (fun ω => (ξ ω a) ^ 2) t)
    (h2 : ((A.card : ℝ) + 1) * t = 1) (h4 : ((A.card : ℝ) + 1) ^ 2 * z ≤ 3)
    (hL : E.Has (fun ω => centeredWidth f q (((3 * √(A.card : ℝ)) * η ω) • u)) L)
    (hR : E.Has (fun ω => centeredWidth f q
      (fun i => ∑ a ∈ A, (√(A.card : ℝ))⁻¹ * ξ ω a * v a i)) R)
    (hmean : MeanHessianIdentity A (fun a => (√(A.card : ℝ))⁻¹ • v a)
      ((3 * √(A.card : ℝ)) • u) L R) :
    centeredWidth f q u ≤ (∑ a ∈ A, centeredWidth f q (v a)) / (A.card : ℝ) := by
  have hN : 1 ≤ (A.card : ℝ) := Nat.one_le_cast.mpr (one_le_card.mpr hA)
  have hscale := absolute_moment E η hN hm ht hz h2 h4
  have htarget := target_bound hf he q u E η hm hscale hL
  have hmid := interpolation A _ _ (metric_distances A hA v u D hC hD hu) hmean
  have ht0 := E.mono (E.const 0) ht (fun ω => sq_nonneg (η ω))
  have hbudget := probe_mean_bound hf he q A hA v E ξ hξ hcoord (by linarith only [h2, ht0]) hR
  exact htarget.trans (hmid.trans hbudget)

end SFM.Sphere
