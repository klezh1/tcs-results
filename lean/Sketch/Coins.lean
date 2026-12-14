module

public import Sketch.Basic

/-!
The reference and tilted coins. Along each branch the likelihood ratio
is bounded by a dyadic weight paid for by the accepted target mass.
-/

@[expose] public section
namespace Sketch.Params
noncomputable section

variable (p : Params)

theorem step_pos : 0 < p.step :=
  div_pos p.hT (mul_pos p.Kpos p.Jpos)

theorem mass_pos : 0 < p.mass := mul_pos p.Kpos p.hT

theorem cap_pos : 0 < p.cap :=
  mul_pos (mul_pos (by norm_num) p.mass_pos) (pow_pos (by norm_num) _)

theorem prob_pos (u : ℚ) : 0 < p.prob u := by
  unfold prob
  split
  · exact zero_lt_one
  · next h => exact div_pos p.step_pos (p.step_pos.trans (lt_of_not_ge h))

theorem prob_le (u : ℚ) : p.prob u ≤ 1 := by
  unfold prob
  split
  · exact le_rfl
  · next h =>
    have hsu := lt_of_not_ge h
    exact (div_le_one (p.step_pos.trans hsu)).mpr hsu.le

theorem prob_mul {u : ℚ} (hu : 0 ≤ u) : p.prob u * u ≤ p.step := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact p.step_pos.le
  unfold prob
  split
  · next hsu => simpa using hsu
  · exact (div_mul_cancel₀ _ h.ne').le

private theorem boost_le_one (u : ℚ) : p.boost u ≤ 1 :=
  max_le (p.prob_le u) ((div_le_one p.Kpos).mpr p.hK)

private theorem prob_le_boost (u : ℚ) : p.prob u ≤ p.boost u := le_max_left _ _

theorem scale_le {x d : ℚ} (h : p.ScaleOK x d) (hx : x ≤ p.T) : d ≤ 2 ^ p.J := by
  obtain ⟨_, j, hd, hj⟩ := h
  have hcast : (j : ℚ) ≤ p.J :=
    le_of_mul_le_mul_right (hj.trans (mul_le_mul_of_nonneg_left hx p.Jpos.le)) p.hT
  exact hd.trans (pow_le_pow_right₀ (by norm_num) (Nat.cast_le.mp hcast))

/-- Charge a ratio at most max(1,t) to at most t units of dyadic exponent. -/
private theorem dyadic_bound {t : ℚ} (ht : 0 ≤ t) :
    ∃ j : ℕ, (j : ℚ) ≤ t ∧ max 1 t ≤ 2 ^ j := by
  have hn : 0 ≤ t.floor := Rat.le_floor_iff.mpr (by simpa using ht)
  let j := t.floor.toNat
  have hj : (j : ℤ) = t.floor := Int.toNat_of_nonneg hn
  have hlo := Rat.floor_le t
  have hup := Rat.lt_floor_add_one t
  rw [← hj] at hlo hup
  push_cast at hlo hup
  refine ⟨j, hlo, max_le (one_le_pow₀ (by norm_num)) (hup.le.trans ?_)⟩
  have hpow : j + 1 ≤ 2 ^ j := Nat.add_one_le_iff.mpr Nat.lt_two_pow_self
  exact_mod_cast hpow

private theorem boost_ratio_le (u : ℚ) :
    p.boost u / p.prob u ≤ max 1 (p.J * u / p.T) := by
  apply (div_le_iff₀ (p.prob_pos u)).mpr
  apply max_le
  · exact le_mul_of_one_le_left (p.prob_pos u).le (le_max_left _ _)
  · by_cases h : u ≤ p.step
    · rw [prob, ite_eq_left h, mul_one]
      exact ((div_le_one p.Kpos).mpr p.hK).trans (le_max_left _ _)
    · have hu := p.step_pos.trans (lt_of_not_ge h)
      calc
        1 / p.K = (p.J * u / p.T) * p.prob u := by
          rw [prob, ite_eq_right h, step]
          have hk := p.Kpos
          have hj := p.Jpos
          have ht := p.hT
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (p.prob_pos u).le

theorem scale_yes {x d u : ℚ} (h : p.ScaleOK x d) (hu : 0 ≤ u) :
    p.ScaleOK (x + u) (d * (p.boost u / p.prob u)) := by
  obtain ⟨hd, j, hj, hx⟩ := h
  obtain ⟨k, hk, hb⟩ := dyadic_bound (div_nonneg (mul_nonneg p.Jpos.le hu) p.hT.le)
  have hr := div_nonneg ((p.prob_pos u).le.trans (p.prob_le_boost u)) (p.prob_pos u).le
  refine ⟨mul_nonneg hd hr, j + k, ?_, ?_⟩
  · rw [pow_add]
    exact mul_le_mul hj ((p.boost_ratio_le u).trans hb) hr (hd.trans hj)
  · rw [Nat.cast_add, add_mul, mul_add]
    exact add_le_add hx ((le_div_iff₀ p.hT).mp hk)

theorem scale_no {x d : ℚ} (h : p.ScaleOK x d) (u : ℚ) :
    p.ScaleOK x (d * ((1 - p.boost u) / (1 - p.prob u))) := by
  obtain ⟨hd, j, hj, hx⟩ := h
  have hr := div_nonneg (sub_nonneg.mpr (p.boost_le_one u)) (sub_nonneg.mpr (p.prob_le u))
  refine ⟨mul_nonneg hd hr, j, le_trans (mul_le_of_le_one_right hd ?_) hj, hx⟩
  rcases (p.prob_le u).eq_or_lt with he | hl
  · simp [he]
  · exact (div_le_one (sub_pos.mpr hl)).mpr (sub_le_sub_left (p.prob_le_boost u) _)

private theorem cancel_likelihood (q r d : ℚ) (h : q = 0 → r = 0) :
    q * (d * (r / q)) = d * r := by
  by_cases hq : q = 0
  · simp [hq, h hq]
  rw [mul_left_comm, mul_div_cancel₀ _ hq]

theorem average_in (u d c : ℚ) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    d * c ≤ p.prob u * ((d * (p.boost u / p.prob u)) * (c + p.step + p.K * u - u)) +
      (1 - p.prob u) * ((d * ((1 - p.boost u) / (1 - p.prob u))) * (c + p.step - u)) := by
  have hz : 1 - p.prob u = 0 → 1 - p.boost u = 0 := by
    intro h
    exact sub_eq_zero.mpr (le_antisymm
      ((sub_eq_zero.mp h).le.trans (p.prob_le_boost u)) (p.boost_le_one u))
  have hb : 1 ≤ p.boost u * p.K :=
    (div_le_iff₀ p.Kpos).mp (le_max_right _ _)
  rw [← mul_assoc (p.prob u), ← mul_assoc (1 - p.prob u),
    cancel_likelihood _ _ _ (fun h => ((p.prob_pos u).ne' h).elim),
    cancel_likelihood _ _ _ hz]
  calc
    d * c ≤ d * c + d * (p.step + (p.boost u * p.K - 1) * u) :=
      le_add_of_nonneg_right (mul_nonneg hd
        (add_nonneg p.step_pos.le (mul_nonneg (sub_nonneg.mpr hb) hu)))
    _ = _ := by ring

theorem average_out (u d c : ℚ) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    d * c ≤ p.prob u * (d * (c + p.step - u)) +
      (1 - p.prob u) * (d * (c + p.step)) := by
  calc
    d * c ≤ d * c + d * (p.step - p.prob u * u) :=
      le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.mpr (p.prob_mul hu)))
    _ = _ := by ring

end
end Sketch.Params
