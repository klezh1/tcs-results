module

public import Precision.Det.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The quadratic tangent to the logarithm at `t` and meeting it again
at `R` dominates it on `(0,R]`. A mean value point between the two
zeros of the error determines the sign of its derivative everywhere.
-/

@[expose] public section
namespace Precision.Det
noncomputable section

private def remainder (a g x : ℝ) : ℝ :=
  Real.log a + (x - a) / a - g * (x - a)^2 - Real.log x

private def remainderSlope (a g x : ℝ) : ℝ :=
  1 / a - g * (2 * (x - a)) - x⁻¹

private theorem remainder_deriv (a g : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (remainder a g) (remainderSlope a g x) x := by
  have h : HasDerivAt (fun z : ℝ => z - a) 1 x := (hasDerivAt_id' x).sub_const a
  have ht := ((h.div_const a).const_add (Real.log a)).sub ((h.fun_pow 2).const_mul g)
  simpa [remainderSlope] using! ht.sub (Real.hasDerivAt_log hx.ne')

private theorem remainder_mvt (a g : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y,
      remainderSlope a g c = (remainder a g y - remainder a g x) / (y - x) :=
  exists_hasDerivAt_eq_slope (remainder a g) (remainderSlope a g) hxy
    (fun _ hz => (remainder_deriv a g (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz => remainder_deriv a g (hx.trans hz.1))

private theorem remainder_factor {a x : ℝ} (g : ℝ) (ha : 0 < a) (hx : 0 < x) :
    remainderSlope a g x * (a * x) = (x - a) * (1 - 2 * g * a * x) := by
  unfold remainderSlope
  field_simp
  ring

/-- The sign of a secant is the sign of the factored derivative at some
interior point. The other stationary point is `m`. -/
private theorem remainder_difference {a g m x y : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hs : 2 * g * a * m = 1)
    (hx : 0 < x) (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y, ∃ p : ℝ, 0 < p ∧
      remainder a g y - remainder a g x = ((c - a) * (m - c)) * p := by
  obtain ⟨c, hc, hf⟩ := remainder_mvt a g hx hxy
  have hc' : 0 < c := hx.trans hc.1
  have hden : 0 < y - x := sub_pos.mpr hxy
  have hprod : 0 < a * c * m := by positivity
  have hmul : remainderSlope a g c * (a * c * m) = (c - a) * (m - c) := by
    calc
      _ = (c - a) * (1 - 2 * g * a * c) * m := by
        rw [← mul_assoc, remainder_factor g ha hc']
      _ = (c - a) * (m - (2 * g * a * m) * c) := by ring
      _ = _ := by rw [hs, one_mul]
  refine ⟨c, hc, (y - x) / (a * c * m), div_pos hden hprod, ?_⟩
  rw [← hmul, hf]
  field_simp

private theorem remainder_strict {a b g x : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : remainder a g b = 0)
    (hx : 0 < x) (hxb : x < b) (hne : x ≠ a) :
    0 < remainder a g x := by
  have hatt : remainder a g a = 0 := by simp [remainder]
  obtain ⟨m, hm, hzero⟩ := remainder_mvt a g ha hab
  rw [hb, hatt, sub_self, zero_div] at hzero
  have hm' := ha.trans hm.1
  have hf := remainder_factor g ha hm'
  rw [hzero, zero_mul] at hf
  have hs : 2 * g * a * m = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left
      (sub_ne_zero.mpr hm.1.ne'))).symm
  rcases lt_or_gt_of_ne hne with hxa | hax
  · obtain ⟨c, hc, p, hp, he⟩ := remainder_difference ha hm' hs hx hxa
    have hsign := mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hc.2) (sub_pos.mpr (hc.2.trans hm.1))) hp
    linarith only [he, hatt, hsign]
  rcases le_or_gt x m with hxm | hmx
  · obtain ⟨c, hc, p, hp, he⟩ := remainder_difference ha hm' hs ha hax
    have hsign := mul_pos
      (mul_pos (sub_pos.mpr hc.1) (sub_pos.mpr (hc.2.trans_le hxm))) hp
    linarith only [he, hatt, hsign]
  · obtain ⟨c, hc, p, hp, he⟩ := remainder_difference ha hm' hs hx hxb
    have hsign := mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr (hax.trans hc.1))
        (sub_neg.mpr (hmx.trans hc.1))) hp
    linarith only [he, hb, hsign]

private theorem remainder_at_R {r : ℝ} (hr : 3 ≤ r) :
    remainder (t r) (gamma r) (R r) = 0 := by
  have ht := t_pos hr
  have hR := R_pos hr
  have hd : R r - t r ≠ 0 := (v_pos hr).ne'
  unfold remainder gamma v
  rw [Real.log_div hR.ne' ht.ne', div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
  field_simp
  ring

private theorem remainder_eq {r : ℝ} (hr : 3 ≤ r) (x : ℝ) :
    remainder (t r) (gamma r) x =
      h₀ r + h₁ r * x - gamma r * x^2 - Real.log x := by
  have ht := t_pos hr
  unfold remainder h₀ h₁
  field_simp
  ring

/-- The quadratic upper bound and its two points of contact. -/
theorem hermite_envelope {r x : ℝ} (hr : 3 ≤ r) (hx : 0 < x) (hxR : x ≤ R r) :
    Real.log x ≤ h₀ r + h₁ r * x - gamma r * x^2 ∧
    (Real.log x = h₀ r + h₁ r * x - gamma r * x^2 ↔ x = t r ∨ x = R r) := by
  have he := remainder_eq hr x
  by_cases h : x = t r ∨ x = R r
  · have hz : remainder (t r) (gamma r) x = 0 := by
      rcases h with h | h
      · rw [h]
        simp [remainder]
      · rw [h]
        exact remainder_at_R hr
    have heq := (sub_eq_zero.mp (he.symm.trans hz)).symm
    exact ⟨heq.le, iff_of_true heq h⟩
  · have hs := remainder_strict (t_pos hr) (t_lt_R hr) (remainder_at_R hr)
      hx (lt_of_le_of_ne hxR (fun e => h (.inr e))) (fun e => h (.inl e))
    rw [he] at hs
    exact ⟨(sub_pos.mp hs).le, iff_of_false (sub_pos.mp hs).ne h⟩

end
end Precision.Det
