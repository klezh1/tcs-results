module

public import SFM.CenterUpdateSupport

/-!
# The exterior sampling cutoffs

The first linear segment handles small retained disagreement. Above
its threshold the discount gives the rejection floor. Its square-root
piece meets the regular coefficient at the final density cutoff.
-/

@[expose] public section
namespace SFM.CenterUpdate.Exterior
open Finset Budget EpochCounts
open scoped Classical
noncomputable section

variable (s : Scale) {u v d : ℝ}

/-- Uniform slack from shifting an exponent by one unit. -/
theorem charge {a b : ℤ} (h : a + b ≥ 1) (hu : 0 ≤ u)
    (hc : v ≤ 32 * u) (hd : s.p a * u ≤ d) : v ≤ s.p b * d := by
  refine hc.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd (s.nn b)))
  rw [← mul_assoc,s.mul]
  apply mul_le_mul_of_nonneg_right _ hu
  have h₀ := s.step_le (show (0 : ℤ) < b+a by omega)
  rwa [s.pzero,mul_one] at h₀

theorem unit_bound {a b : ℤ} (h : 0 ≤ b+a) (hd : s.p a ≤ d) :
    1 ≤ s.p b * d :=
  (show 1 ≤ s.p b * s.p a by rw [s.mul,← s.pzero]; exact s.mono h).trans
    (mul_le_mul_of_nonneg_left hd (s.nn _))

/-- If the regular linear slope fails, the common square-root
piece pays the larger floor needed for witness charging. -/
theorem dense (hu : 0 ≤ u) (hd : discount s u ≤ d)
    (hlt : d < s.p (-15872000) * u) :
    1 ≤ s.p 16128513 * d := by
  have hh : s.p (-15872000) * u ≤ discount s u ∨ s.p (-16128512) ≤ discount s u := by
    rcases le_total u (s.p (-256512)) with he | he
    · left
      refine le_min (mul_le_mul_of_nonneg_right (s.mono (by decide)) hu) (le_min ?_
        ((mul_le_mul_of_nonneg_right (s.mono (by decide)) hu).trans
          (le_add_of_nonneg_left (s.nn _))))
      have hr : Real.sqrt u ≤ s.p (-128256) := by
        rw [Real.sqrt_le_iff]
        exact ⟨s.nn _, by rw [sq,s.mul]; exact he⟩
      have hm : s.p (-15872000) * Real.sqrt u ≤ s.p (-16000256) :=
        s.combine hr (by decide)
      rw [← Real.mul_self_sqrt hu,Real.sqrt_mul_self (Real.sqrt_nonneg _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)
    · right
      have ht : s.p (-128256) ≤ Real.sqrt u :=
        (Real.le_sqrt (s.nn _) hu).mpr (by rw [sq,s.mul]; exact he)
      have h₁ := mul_le_mul_of_nonneg_left he (s.nn (-256))
      have h₂ := mul_le_mul_of_nonneg_left ht (s.nn (-16000256))
      have h₃ := mul_le_mul_of_nonneg_left he (s.nn (-800000))
      rw [s.mul] at h₁ h₂ h₃
      exact le_min ((s.mono (by decide)).trans h₁) (le_min h₂
        (((s.mono (by decide)).trans h₃).trans (le_add_of_nonneg_left (s.nn _))))
  exact unit_bound s (by decide) ((hh.resolve_left (fun h => hlt.not_ge (h.trans hd))).trans hd)

theorem empirical {x : ℝ} (hx : x ≤ 1) (hu : 0 ≤ u) (hx' : x ≤ 4*u)
    (h : s.p 15872001 * d < x) :
    d < s.p (-15872000) * u ∧ d < s.p (-15872001) := by
  constructor
  · exact lt_of_not_ge fun he => h.not_ge (charge s (by decide) hu
      (hx'.trans (mul_le_mul_of_nonneg_right (by norm_num) hu)) he)
  · exact lt_of_not_ge fun he => h.not_ge (hx.trans (unit_bound s (by decide) he))

end
end SFM.CenterUpdate.Exterior
