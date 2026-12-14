module

public import Precision.Det.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The scalar inequality for clipped inverse degrees. We handle all real
targets at least three. Bounds on the logarithm at 9/2 and two tangent
inequalities give the required estimates on the coefficients. The
tail estimate then reduces to a polynomial on the interval [0, 1/2].
-/

@[expose] public section
namespace Precision.Det
noncomputable section

/-! ### Two logarithm estimates -/

/-- The error after dividing the cubic lower bound for entropy by x. -/
private def logError (x : ℝ) : ℝ :=
  Real.log x + x^2 / 6 - x + 1/2 + x⁻¹ / 3

private theorem logError_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt logError ((x - 1)^3 / (3 * x^2)) x := by
  have hi := hasDerivAt_id' x
  have h := ((((Real.hasDerivAt_log hx.ne').add ((hi.fun_pow 2).div_const 6)).sub hi).add_const
    (1/2)).add ((hasDerivAt_inv hx.ne').div_const 3)
  convert h using 1
  · rfl
  norm_num
  field_simp
  ring

private theorem logError_mvt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y,
      (c - 1)^3 / (3 * c^2) = (logError y - logError x) / (y - x) :=
  exists_hasDerivAt_eq_slope logError (fun c => (c - 1)^3 / (3 * c^2)) hxy
    (fun _ hz => (logError_deriv (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz => logError_deriv (hx.trans hz.1))

private theorem entropy_lower {a : ℝ} (ha : 0 < a) :
    (a - 1)^2 / 2 - (a - 1)^3 / 6 ≤ a * Real.log a - a + 1 := by
  have hone : logError 1 = 0 := by norm_num [logError]
  have hn : 0 ≤ logError a := by
    rcases lt_trichotomy a 1 with h | h | h
    · obtain ⟨c,hc,he⟩ := logError_mvt ha h
      have hnum : (c - 1)^3 ≤ 0 := by
        rw [show (c - 1)^3 = (c - 1)^2 * (c - 1) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hc.2.le)
      have hs := div_nonpos_of_nonpos_of_nonneg hnum
        (show 0 ≤ 3 * c^2 by positivity)
      rw [he, hone, div_le_iff₀ (sub_pos.mpr h), zero_mul] at hs
      linarith
    · rw [h, hone]
    · obtain ⟨c,hc,he⟩ := logError_mvt zero_lt_one h
      have hp := sub_pos.mpr hc.1
      have hs : 0 ≤ (c - 1)^3 / (3 * c^2) := by positivity
      rw [he, hone, le_div_iff₀ (sub_pos.mpr h), zero_mul] at hs
      linarith
  have he : a * logError a =
      a * Real.log a - a + 1 - ((a - 1)^2 / 2 - (a - 1)^3 / 6) := by
    unfold logError
    field_simp
    ring
  have hm := mul_nonneg ha.le hn
  rw [he] at hm
  exact sub_nonneg.mp hm

/-- Three terms of the logarithm series at 1/5 and 1/3 suffice. -/
private theorem log_anchor :
    3/2 < Real.log (9/2) ∧ Real.log (9/2) < 151/100 := by
  have a := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num) 3
  have b := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 3
  have c := Real.log_div_le_sum_range_add (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num) 3
  have d := Real.log_div_le_sum_range_add (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at a b c d
  rw [show (9/2:ℝ) = (3/2)^2 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith

/-! ### Parameter bounds from tangents at the anchor -/

variable {r : ℝ}

private theorem ratio_lower (hr : 3 ≤ r) : 9/2 ≤ R r / t r := by
  rw [le_div_iff₀ (t_pos hr)]
  unfold t R
  nlinarith [sq_nonneg (r - 3)]

private theorem lam_identity (hr : 3 ≤ r) :
    lam r * (R r / t r - 1)^2 =
      R r / t r * (R r / t r - 1 - Real.log (R r / t r)) := by
  have ht := t_pos hr
  have hv := v_pos hr
  unfold lam gamma
  field_simp
  unfold v
  ring

private theorem lam_bounds_aux {z l : ℝ} (hz : 9/2 ≤ z)
    (he : l * (z - 1)^2 = z * (z - 1 - Real.log z)) :
    73/100 < l ∧ 13/14 ≤ (1-l) * (z-1) := by
  have hp : 0 < z := by linarith
  have ha := log_anchor
  constructor
  · have hu := Real.log_le_sub_one_of_pos (show 0 < z / (9/2) by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at hu
    have hlog : Real.log z < 151/100 + z / (9/2) - 1 := by linarith [ha.2]
    have hm := mul_lt_mul_of_pos_left hlog hp
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (z - 1))
    rw [he]
    nlinarith only [hm, hz, sq_nonneg (z - 9/2)]
  · have hd := Real.log_le_sub_one_of_pos (show 0 < (9/2) / z by positivity)
    rw [Real.log_div (by norm_num) hp.ne'] at hd
    have hlog : 5/2 - Real.log z ≤ (9/2) / z := by linarith [ha.1]
    rw [le_div_iff₀ hp] at hlog
    apply le_of_mul_le_mul_right _ (show 0 < z - 1 by linarith)
    nlinarith only [hlog, he, hz]

private theorem lam_bounds (hr : 3 ≤ r) :
    73/100 < lam r ∧ 13/14 ≤ (1 - lam r) * (R r / t r - 1) :=
  lam_bounds_aux (ratio_lower hr) (lam_identity hr)

private theorem lam_lt_one (hr : 3 ≤ r) : lam r < 1 := by
  have hp : 0 < R r / t r - 1 := by linarith [ratio_lower hr]
  have h := (lam_bounds hr).2
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith : 0 < (1-lam r)*(R r/t r - 1)) hp.le)

private theorem t_mul_u (hr : 3 ≤ r) : t r * u r = 2 * lam r - 1 := by
  have ht := t_pos hr
  unfold u lam
  field_simp

private theorem rt_mul_C (r : ℝ) : r * (t r * C r) = lam r := by
  unfold lam C R
  ring

private theorem coeff_pos (hr : 3 ≤ r) : 0 < C r :=
  mul_pos (by linarith) (gamma_pos hr)

private theorem coeff_lt_u (hr : 3 ≤ r) : C r < u r := by
  have ht := t_pos hr
  have hm := mul_le_mul_of_nonneg_right hr (mul_pos ht (coeff_pos hr)).le
  rw [rt_mul_C] at hm
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [t_mul_u hr]
  linarith only [hm, (lam_bounds hr).1]

theorem alpha_pos_real (r : ℝ) (hr : 3 ≤ r) : 0 < alpha r := by
  exact div_pos (by linarith [coeff_lt_u hr]) (by linarith)

theorem alpha_pos (r : ℕ) (hr : 3 ≤ r) : 0 < alpha (r : ℝ) :=
  alpha_pos_real r (by exact_mod_cast hr)

/-! ### The two clipped tails -/

private def capSlope (r a : ℝ) : ℝ :=
  -Real.log a + u r + r * C r * (2 * theta * (a-1) + theta^2 * (a-1)^2)

private theorem tail_polynomial {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    -195 + 66*x + 497*x^2 + 198*x^3 + 28*x^4 ≤ 0 := by
  linarith only [hx', pow_le_pow_left₀ hx hx' 2, pow_le_pow_left₀ hx hx' 3,
    pow_le_pow_left₀ hx hx' 4]

/-- Here x is 1/t. We clear the two positive denominators in the
logarithm and coefficient bounds before applying the polynomial test. -/
private theorem tail_aux {x l : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2)
    (h : 13/14 * x ≤ (1-l) * (1+x+x^2)) :
    -Real.log (1+x) + (2*l-1)*x + l*x*(4/5*x + 4/25*x^2) ≤ 0 := by
  have hlog := Real.le_log_one_add_of_nonneg hx.le
  rw [div_le_iff₀ (show 0 < x + 2 by positivity)] at hlog
  have h₁ := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 1+x+x^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h
    (show 0 ≤ x * (2 + 4/5*x + 4/25*x^2) * (x+2) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (tail_polynomial hx.le hx') (sq_nonneg x)
  apply le_of_mul_le_mul_right _ (show 0 < (1+x+x^2) * (x+2) by positivity)
  ring_nf at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃]

private theorem capSlope_nonpos (hr : 3 ≤ r) : capSlope r (L r) ≤ 0 := by
  have ht := t_pos hr
  have hx : 0 < 1 / t r := by positivity
  have hx' : 1 / t r ≤ 1/2 := by
    rw [div_le_iff₀ ht]
    unfold t
    linarith
  have hratio : (R r / t r - 1) * (1 / t r) = 1 + 1 / t r + (1 / t r)^2 := by
    unfold R
    field_simp
    unfold t
    ring
  have h := mul_le_mul_of_nonneg_right (lam_bounds hr).2 hx.le
  rw [mul_assoc, hratio] at h
  have hL : L r = 1 + 1 / t r := by
    unfold L
    field_simp
    unfold t
    ring
  have hu : u r = (2 * lam r - 1) * (1 / t r) := by
    rw [← t_mul_u hr]
    field_simp
  have hC : r * C r = lam r * (1 / t r) := by
    rw [← rt_mul_C]
    field_simp
  unfold capSlope
  rw [hL, hu, hC, add_sub_cancel_left]
  unfold theta
  convert tail_aux hx hx' h using 1
  ring

private theorem tail_nonpos (hr : 3 ≤ r) (x : ℝ) :
    (x - cap r x) * capSlope r (cap r x) ≤ 0 := by
  unfold cap
  rcases le_total x (L r) with h | h
  · rw [min_eq_left h, sub_self, zero_mul]
  · rw [min_eq_right h]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (capSlope_nonpos hr)

private theorem clip_both (hr : 3 ≤ r) (x y : ℝ) :
    P r x y ≤ P r (cap r x) (cap r y) := by
  have hcap (a : ℝ) : cap r (cap r a) = cap r a := min_eq_left (min_le_right _ _)
  have he : P r x y = P r (cap r x) (cap r y) +
      ((x - cap r x) * capSlope r (cap r x) + (y - cap r y) * capSlope r (cap r y)) := by
    simp only [P, hcap, tangent, capSlope]
    ring
  rw [he]
  exact add_le_of_nonpos_right (add_nonpos (tail_nonpos hr x) (tail_nonpos hr y))

/-! ### Reduction to the diagonal -/

private def offCoeff (r p : ℝ) : ℝ :=
  B r / 2 + C r * p^2 / 2 - 2 * theta * r * C r * (p-1)

private theorem offCoeff_nonneg (hr : 3 ≤ r) (p : ℝ) : 0 ≤ offCoeff r p := by
  have ht := t_pos hr
  have hr' : 0 < r := by linarith
  have hl : 0 ≤ lam r := by linarith [(lam_bounds hr).1]
  have hmax : 1 + r/5 + 4*r*p/5 - p^2/2 ≤ 1 + r/5 + 8*r^2/25 := by
    nlinarith only [sq_nonneg (p - 4*r/5)]
  have hbound := (mul_le_mul_of_nonneg_left hmax hl).trans
    (mul_le_of_le_one_left (by positivity) (lam_lt_one hr).le)
  have he : r * t r * offCoeff r p =
      r^2/2 - lam r * (1 + r/5 + 4*r*p/5 - p^2/2) := by
    unfold offCoeff B C u theta lam R
    field_simp
    unfold t
    ring
  apply le_of_mul_le_mul_left _ (mul_pos hr' ht)
  rw [mul_zero, he]
  nlinarith only [hbound, hr, sq_nonneg (r - 3)]

private theorem to_diagonal (hr : 3 ≤ r) {a b : ℝ} (ha : a ≤ L r) (hb : b ≤ L r) :
    P r a b ≤ (P r a a + P r b b) / 2 := by
  have he : P r a b = (P r a a + P r b b) / 2 - (a-b)^2 * offCoeff r (a+b) := by
    simp only [P, cap, min_eq_left ha, min_eq_left hb, tangent, offCoeff]
    ring
  rw [he]
  exact sub_le_self _ (mul_nonneg (sq_nonneg _) (offCoeff_nonneg hr _))

/-! ### Convex coefficient on the diagonal -/

private def diagCoeff (r a : ℝ) : ℝ :=
  -u r + C r * (a+1)^2 - 32/25 * r * C r * a + (a-1)/3

private theorem diag_zero (hr : 3 ≤ r) :
    diagCoeff r 0 ≤ -(223 / (30000 * t r)) := by
  have ht : 2 ≤ t r := by unfold t; linarith
  have hp := t_pos hr
  have hb : 223 / (30000 * t r) ≤ 1/3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold diagCoeff
  linarith only [hb, coeff_lt_u hr]

private theorem diag_endpoint (hr : 3 ≤ r) :
    diagCoeff r (L r) ≤ -(223 / (30000 * t r)) := by
  have ht : 2 ≤ t r := by unfold t; linarith
  have hp := t_pos hr
  have hr' : 0 < r := by linarith
  have h₁ : 68 / (25 * t r) ≤ 34 / 25 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₂ : 1 / ((t r)^2 * r) ≤ 1/12 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul (pow_le_pow_left₀ (by norm_num) ht 2) hr (by norm_num)
      (sq_nonneg (t r))
    linarith only [hh]
  have hj : 551/300 ≤ 82/25 - 68/(25*t r) - 1/((t r)^2*r) := by
    linarith only [h₁, h₂]
  have hl : 0 ≤ lam r := by linarith [(lam_bounds hr).1]
  have hm := mul_le_mul (lam_bounds hr).1.le hj (by norm_num) hl
  have he : t r * diagCoeff r (L r) =
      4/3 - lam r * (82/25 - 68/(25*t r) - 1/((t r)^2*r)) := by
    unfold diagCoeff u L C lam R
    field_simp
    unfold t
    ring
  apply le_of_mul_le_mul_left _ hp
  rw [he, show t r * -(223 / (30000 * t r)) = -(223/30000) by field_simp]
  linarith only [hm]

private theorem diag_bound (hr : 3 ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a ≤ L r) :
    diagCoeff r a ≤ -(223 / (30000 * t r)) := by
  have hL : 0 < L r := ha.trans_le ha'
  have hd := sub_nonneg.mpr ha'
  have he : L r * diagCoeff r a =
      a * diagCoeff r (L r) + (L r-a) * diagCoeff r 0 -
        C r * a * (L r-a) * L r := by
    unfold diagCoeff
    ring
  have h₁ := mul_le_mul_of_nonneg_left (diag_endpoint hr) ha.le
  have h₂ := mul_le_mul_of_nonneg_left (diag_zero hr) hd
  have hC := coeff_pos hr
  have h₃ : 0 ≤ C r * a * (L r-a) * L r := by positivity
  apply le_of_mul_le_mul_left _ hL
  rw [he]
  linarith only [h₁, h₂, h₃]

private theorem diagonal (hr : 3 ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a ≤ L r) :
    P r a a ≤ -(223 / (30000 * t r)) * (a-1)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (diag_bound hr ha ha') (sq_nonneg (a-1)))
  have he : P r a a = diagCoeff r a * (a-1)^2 -
      2 * (a * Real.log a - a + 1 - ((a-1)^2 / 2 - (a-1)^3 / 6)) := by
    simp only [P, cap, min_eq_left ha', tangent, theta, B, diagCoeff]
    ring
  rw [he]
  exact sub_le_self _ (mul_nonneg (by norm_num) (sub_nonneg.mpr (entropy_lower ha)))

/-- Quantitative deficit for a single edge. The right hand side is
strictly negative if either clipped inverse degree differs from one. -/
theorem scalar_quantitative (r : ℝ) (hr : 3 ≤ r) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    P r x y ≤ -(223 / (60000 * t r)) * ((cap r x - 1)^2 + (cap r y - 1)^2) := by
  have ha : cap r x ≤ L r := min_le_right _ _
  have hb : cap r y ≤ L r := min_le_right _ _
  have hd := add_le_add (diagonal hr (cap_pos hr hx) ha) (diagonal hr (cap_pos hr hy) hb)
  refine (clip_both hr x y).trans ((to_diagonal hr ha hb).trans ?_)
  refine (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  have ht := t_pos hr
  field_simp
  ring

/-- The residual in the scaled determinant estimate is nonpositive. -/
theorem scalar_le_real (r : ℝ) (hr : 3 ≤ r) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    P r x y ≤ 0 := by
  have ht := t_pos hr
  exact (scalar_quantitative r hr x y hx hy).trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))

theorem scalar_le (r : ℕ) (hr : 3 ≤ r) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    P (r : ℝ) x y ≤ 0 :=
  scalar_le_real r (by exact_mod_cast hr) x y hx hy

private theorem one_lt_cap_level (hr : 3 ≤ r) : 1 < L r := by
  apply (one_lt_div (t_pos hr)).mpr
  unfold t
  linarith

/-- The two original inverse degrees must both be one at equality. -/
theorem scalar_eq_zero_iff {r x y : ℝ} (hr : 3 ≤ r) (hx : 0 < x) (hy : 0 < y) :
    P r x y = 0 ↔ x = 1 ∧ y = 1 := by
  have hL := one_lt_cap_level hr
  constructor
  · intro he
    have ht := t_pos hr
    have h := scalar_quantitative r hr x y hx hy
    rw [he, neg_mul] at h
    have hs : (cap r x - 1)^2 + (cap r y - 1)^2 ≤ 0 := by
      apply le_of_mul_le_mul_left _ (show 0 < 223 / (60000 * t r) by positivity)
      rw [mul_zero]
      exact nonpos_of_neg_nonneg h
    have aux (a : ℝ) (ha : (cap r a - 1)^2 ≤ 0) : a = 1 := by
      have hc := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _)))
      rcases le_total a (L r) with ha' | ha'
      · rwa [cap, min_eq_left ha'] at hc
      · rw [cap, min_eq_right ha'] at hc
        exact (hL.ne hc.symm).elim
    exact ⟨aux x (by linarith only [hs, sq_nonneg (cap r y - 1)]),
      aux y (by linarith only [hs, sq_nonneg (cap r x - 1)])⟩
  · rintro ⟨rfl, rfl⟩
    simp only [P, cap, min_eq_left hL.le, Real.log_one, tangent]
    ring

/-- Integrality forces a squared deviation of at least 1/(r+1)²
whenever a positive degree differs from the target. -/
theorem cap_sq_irregular {r d : ℕ} (hr : 3 ≤ r) (hd : 0 < d) (hne : d ≠ r) :
    (1 / ((r : ℝ) + 1))^2 ≤ (cap r ((r : ℝ) / d) - 1)^2 := by
  have hr' : 3 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have ht := t_pos hr'
  rcases lt_or_gt_of_ne hne with h | h
  · have hd' : (d : ℝ) + 1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hdt : (d : ℝ) ≤ t r := by unfold t; linarith
    have hcl : L r ≤ (r : ℝ) / d := div_le_div_of_nonneg_left hr₀.le hd₀ hdt
    have hm : L r - 1 = 1 / t r := by
      unfold L
      field_simp
      unfold t
      ring
    rw [cap, min_eq_right hcl, hm]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left zero_le_one ht (by unfold t; linarith)) 2
  · have hd' : (r : ℝ) + 1 ≤ d := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hq := div_le_div_of_nonneg_left hr₀.le (by positivity) hd'
    have hcl : cap r ((r : ℝ) / d) ≤ (r : ℝ) / (r + 1) :=
      (min_le_left _ _).trans hq
    have hp : 0 < (r : ℝ) + 1 := by positivity
    have hm : (r : ℝ) / (r + 1) + 1 / (r + 1 : ℝ) = 1 := by field_simp
    rw [← neg_sq (cap r ((r : ℝ) / d) - 1)]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hcl, hm]) 2

/-- The penalty is counted once for each irregular endpoint of an edge. -/
theorem scalar_degree_penalty {r d e : ℕ} (hr : 3 ≤ r) (hd : 0 < d) (he : 0 < e) :
    P r ((r : ℝ) / d) ((r : ℝ) / e) ≤
      -(223 / (60000 * t r * ((r : ℝ) + 1)^2)) *
        ((if d = r then 0 else 1) + (if e = r then 0 else 1)) := by
  have hr' : 3 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  have ht := t_pos hr'
  have aux (a : ℕ) (ha : 0 < a) :
      (1 / ((r : ℝ) + 1))^2 * (if a = r then 0 else 1) ≤
        (cap r ((r : ℝ) / a) - 1)^2 := by
    split
    · rw [mul_zero]
      exact sq_nonneg _
    · rename_i h
      rw [mul_one]
      exact cap_sq_irregular hr ha h
  have h := scalar_quantitative r hr' ((r : ℝ) / d) ((r : ℝ) / e)
    (by positivity) (by positivity)
  refine h.trans ((mul_le_mul_of_nonpos_left (add_le_add (aux d hd) (aux e he))
    (neg_nonpos.mpr (by positivity))).trans_eq ?_)
  field_simp

end
end Precision.Det
