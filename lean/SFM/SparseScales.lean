module

public import SFM.EpochCountsBirth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two stopping spans for sparse coordinates

Small coefficients can matter only above the crossover of the
square-root discount with the linear cost b d. This leaves room for
a larger stopping span and a larger additive perturbation there.
The exponents use the integer grid of SFM.Budget.
-/

@[expose] public section
namespace SFM.Sparse
open EpochCounts Budget
noncomputable section

variable (s : Scale)

/-- The base floor on two distinct live representatives. -/
theorem discount_floor {d : ℝ} (hd : s.p (-32000064) ≤ d) :
    s.p (-32000320) ≤ discount s d := by
  have hh := (s.nn _).trans hd
  refine le_min ?_ (le_min ?_ ?_)
  · have h := mul_le_mul_of_nonneg_left hd (s.nn (-256))
    rw [s.mul] at h
    exact h
  · have ht : s.p (-16000032) ≤ Real.sqrt d :=
      (Real.le_sqrt (s.nn _) hh).mpr (by rw [sq, s.mul]; exact hd)
    have h := mul_le_mul_of_nonneg_left ht (s.nn (-16000256))
    rw [s.mul] at h
    exact (s.mono (by decide)).trans h
  · exact le_add_of_nonneg_right (mul_nonneg (s.nn _) hh)

/-- The minimum of b d and k³⁰/(n ρ¹⁶) is always paid by the base.
The two coincide at k⁶⁰/(n ρ¹⁶). -/
theorem discount_sparse {d : ℝ} (hd : 0 ≤ d) :
    min (s.p (-960000) * d) (s.p (-31040512)) ≤ discount s d := by
  refine le_min ((min_le_left _ _).trans
    (mul_le_mul_of_nonneg_right (s.mono (by decide)) hd)) (le_min ?_ ?_)
  · rcases le_total d (s.p (-30080512)) with hl | hh
    · refine (min_le_left _ _).trans ?_
      rw [← Real.mul_self_sqrt hd, Real.sqrt_mul_self (Real.sqrt_nonneg _), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hr : Real.sqrt d ≤ s.p (-15040256) := by
        rw [Real.sqrt_le_iff]
        exact ⟨s.nn _, by rw [sq, s.mul]; exact hl⟩
      exact s.combine hr (by decide)
    · have hr : s.p (-15040256) ≤ Real.sqrt d :=
        (Real.le_sqrt (s.nn _) hd).mpr (by rw [sq, s.mul]; exact hh)
      have h := mul_le_mul_of_nonneg_left hr (s.nn (-16000256))
      rw [s.mul] at h
      exact (min_le_right _ _).trans h
  · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right
      (s.mono (by decide)) hd).trans (le_add_of_nonneg_left (s.nn _)))

/-- Small movements or a sufficiently large base. The scalar offset
appears in both costs, which is important for this dichotomy. -/
theorem crossover {r d u v t m : ℝ} (hr : r ≤ s.p (-960000))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hm : m ≤ r * d + |t| / 16) :
    m ≤ birthMetric s u v d t ∨
    (s.p (-30080512) ≤ d ∧ s.p (-31040512) ≤ birthMetric s u v d t) := by
  have hc := discount_sparse s hd
  have hp := mul_nonneg (le_min hu hv) hd
  have ha := abs_nonneg (u-v)
  unfold birthMetric
  rcases le_total (s.p (-960000) * d) (s.p (-31040512)) with h | h
  · rw [min_eq_left h] at hc
    exact .inl (by linarith only [ha, hp, hm, hc, mul_le_mul_of_nonneg_right hr hd])
  · rw [min_eq_right h] at hc
    right
    refine ⟨?_, by linarith only [hc, ha, hp, abs_nonneg t]⟩
    apply le_of_mul_le_mul_left _ (s.positive (-960000))
    rw [s.mul]
    exact h

def baseFloor (r : ℝ) :=
  if r ≤ s.p (-960000) then s.p (-31040512) else s.p (-32000320)

def stopTarget (r : ℝ) :=
  if r ≤ s.p (-960000) then s.p (-31136000) else s.p (-32000352)

theorem floor_pos (r : ℝ) : 0 < baseFloor s r := by
  unfold baseFloor
  split <;> exact s.positive _

theorem target_min (r : ℝ) : s.p (-32000352) ≤ stopTarget s r := by
  unfold stopTarget
  split <;> exact s.mono (by decide)

theorem target_pos (r : ℝ) : 0 < stopTarget s r :=
  (s.positive _).trans_le (target_min s r)

theorem room (r : ℝ) : 32 * (s.p 2 * stopTarget s r) ≤ baseFloor s r := by
  unfold stopTarget baseFloor
  split <;> rw [s.mul] <;> exact s.step_le (by decide)

theorem pair_alt {r d u v t m : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : s.p (-32000064) ≤ d)
    (hm : m ≤ r * d + |t| / 16) :
    m ≤ birthMetric s u v d t ∨ baseFloor s r ≤ birthMetric s u v d t := by
  have hn := (s.nn _).trans hd
  unfold baseFloor
  split
  · rename_i hr
    exact (crossover s hr hu hv hn hm).imp_right And.right
  · right
    unfold birthMetric
    linarith only [discount_floor s hd, mul_nonneg (le_min hu hv) hn, abs_nonneg (u-v),
      abs_nonneg t]

/-- A pair requiring a sparse witness both exceeds the appropriate
base floor and has enough direct disagreement at coefficient r. -/
theorem needed {r d u v t m : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : s.p (-32000064) ≤ d) (hd' : d ≤ 1)
    (hr : 0 ≤ r) (hm : m ≤ r * d + |t| / 16)
    (hneed : 2 * birthMetric s u v d t ≤ m) :
    2 * baseFloor s r ≤ m ∧ m / 2 ≤ r * d ∧ m ≤ 2 * r := by
  obtain ⟨hc, _, ht⟩ := metric_lower s hu hv ((s.nn _).trans hd) hd'
  have hp := (s.positive _).trans_le ((discount_floor s hd).trans hc)
  have hf := (pair_alt s hu hv hd hm).resolve_left (by linarith only [hp, hneed])
  exact ⟨by linarith only [hf,hneed], by linarith only [ht, hm, hneed],
    by linarith only [ht,hm,hneed,mul_le_of_le_one_right hr hd']⟩

end
end SFM.Sparse
