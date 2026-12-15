module

public import SFM.BaseFieldScale
public import SFM.CenterUpdateBase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Selecting a public separation from a contact

The threshold is chosen on a finite dyadic list. At every opposite
pair the price crosses the required height. Looking one step before
the first crossing gives a common lower bound on the distances and
an upper bound on the height. This also controls distances inside
a tile without inverting a square root or assuming a unique root.
-/

@[expose] public section
namespace SFM.BaseField
open Budget EpochCounts CenterUpdate
noncomputable section

variable (b : Scale) {a a' t u h L P z D : ℝ}

theorem price_mono (ha : 0 ≤ a) (ht : t ≤ u) :
    price b a t ≤ price b a u :=
  add_le_add (mul_le_mul_of_nonneg_left ht ha) (discount_mono b ht)

theorem price_nn (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ price b a t :=
  add_nonneg (mul_nonneg ha ht) (discount_nn b ht)

theorem price_slope (ht : 0 ≤ t) (hu : t ≤ u) :
    t * price b a u ≤ u * price b a t := by
  unfold price
  linarith only [discount_slope b ht hu]

theorem price_double (ht : 0 ≤ t) :
    price b a (2 * t) ≤ 2 * price b a t := by
  unfold price
  linarith only [discount_double b ht (le_refl _)]

theorem price_compare (ha : a ≤ 2 * a') (ht : 0 ≤ t) :
    price b a t ≤ 2 * price b a' t := by
  unfold price
  linarith only [mul_le_mul_of_nonneg_right ha ht, discount_nn b ht]

/-- The contact itself bounds the largest geometric scale in use. -/
theorem price_unit (ha : a ≤ b.p (-15872000)) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    price b a t ≤ 2 * b.p (-15872000) := by
  have hl := (mul_le_mul_of_nonneg_right ha ht).trans
    (mul_le_of_le_one_right (b.nn _) ht')
  have hr := Real.sqrt_le_sqrt ht'
  rw [Real.sqrt_one] at hr
  have hd : discount b t ≤ b.p (-16000256) * Real.sqrt t :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc := (hd.trans (mul_le_of_le_one_right (b.nn _) hr)).trans
    (b.mono (show (-16000256:ℤ) ≤ -15872000 by decide))
  unfold price
  linarith

/-- Absorb the positional and exceptional-set terms of the upper metric
estimate. Here μ controls an opposite pair, P is the raw Lipschitz cost
including the plateau separation, and z accounts for rejection and mesh. -/
theorem absorb_contact {μ ν C : ℝ} (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hraw : h ≤ P * μ) (hμ : μ ≤ C * price b a t + ν * (h + z))
    (hs : P * ν ≤ 1 / 4) (hz : P * ν * z ≤ h / 4) :
    h ≤ 2 * P * C * price b a t := by
  linarith only [hraw, mul_le_mul_of_nonneg_left hμ hP,
    mul_le_mul_of_nonneg_right hs hh, hz]

/-- Monotonicity suffices for the lower side of a contact. The other
side uses the slope bound on the discount. -/
theorem dyadic_contact {N : ℕ} (hz : 0 < z) (hu : 1 ≤ z * 2 ^ N)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hc : h ≤ L * b.p 64 * price b a 1) :
    ∃ j ≤ N, let t := z * 2 ^ j
      h ≤ (2 * L) * b.p 64 * price b a t ∧
      ∀ d, z ≤ d → h ≤ L * b.p 64 * price b a d → t ≤ d := by
  classical
  have hC := mul_nonneg hL (b.nn 64)
  have hex : ∃ j : ℕ, j ≤ N ∧ h ≤ L * b.p 64 * price b a (z * 2 ^ j) :=
    ⟨N, le_rfl, hc.trans (mul_le_mul_of_nonneg_left (price_mono b ha hu) hC)⟩
  obtain ⟨hn, hs⟩ := Nat.find_spec hex
  cases e : Nat.find hex with
  | zero =>
    rw [e] at hs
    refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · linarith only [hs, hh]
    · intro d hd _
      simpa using hd
  | succ j =>
    rw [e, pow_succ, ← mul_assoc, mul_comm _ (2:ℝ)] at hs
    rw [e] at hn
    refine ⟨j, by omega, ?_, ?_⟩
    · have ht : 0 ≤ z * 2 ^ j := by positivity
      linarith only [hs, mul_le_mul_of_nonneg_left (price_double (a := a) b ht) hC]
    · intro d _ hd
      by_contra! hlt
      exact Nat.find_min hex (show j < Nat.find hex by omega)
        ⟨by omega, hd.trans (mul_le_mul_of_nonneg_left (price_mono b ha hlt.le) hC)⟩

/-- Every tile whose public payment diameter is sufficiently small has
small actual disagreement. The implication uses only the lower metric
bound and comparison of the two angular coefficients. -/
theorem inside_tile {C δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2 * a') (ht : 0 < t)
    (hu : 0 ≤ u) (hL : 0 ≤ L) (hh : 0 < h)
    (hc : h ≤ L * price b a t) (hmetric : price b a' u ≤ C * D)
    (hdiam : 2 * L * C * D ≤ h * δ) (hδ : δ < 1) :
    u ≤ δ * t := by
  have h₀ : L * price b a u ≤ h * δ := by
    linarith only [mul_le_mul_of_nonneg_left (price_compare b ha' hu) hL,
      mul_le_mul_of_nonneg_left hmetric hL, hdiam]
  have hlt : u < t := by
    by_contra! hge
    have hh' := (hc.trans (mul_le_mul_of_nonneg_left (price_mono b ha hge) hL)).trans h₀
    exact (mul_lt_of_lt_one_right hh hδ).not_ge hh'
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_left (price_slope (a := a) b hu hlt.le) hL,
    mul_le_mul_of_nonneg_left h₀ ht.le, mul_le_mul_of_nonneg_left hc hu]

/-- A window at least one inverse-size unit wide is separated well above
the tree diameter and the rejected mass scales. -/
theorem large_window (ha : a ≤ b.p (-15872000)) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hL' : L ≤ b.p 1)
    (hh : b.p (-32000000) ≤ h) (hc : h ≤ L * b.p 64 * price b a t) :
    b.p (-31200066) ≤ t := by
  by_contra! hsmall
  have hd : discount b t ≤ b.p (-32000320) + b.p (-800000) * t :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hp : price b a t ≤ b.p (-32000320) + 2 * b.p (-800000) * b.p (-31200066) := by
    unfold price
    linarith only [hd, mul_le_mul_of_nonneg_right
      (ha.trans (b.mono (show (-15872000:ℤ) ≤ -800000 by decide))) ht,
      mul_le_mul_of_nonneg_left hsmall.le (b.nn (-800000))]
  have h₁ := (hh.trans hc).trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg hL (b.nn 64)))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL' (b.nn 64))
    (show 0 ≤ b.p (-32000320) + 2 * b.p (-800000) * b.p (-31200066) from
      add_nonneg (b.nn _) (mul_nonneg (mul_nonneg (by norm_num) (b.nn _)) (b.nn _)))
  have h₃ := h₁.trans h₂
  rw [mul_assoc 2, b.mul, b.mul, mul_add, b.mul, mul_left_comm _ 2, b.mul] at h₃
  change b.p (-32000000) ≤ b.p (-32000255) + 2 * b.p (-32000001) at h₃
  linarith only [h₃, b.mono (show (-32000255:ℤ) ≤ -32000001 by decide),
    b.step_le (show (-32000001:ℤ) < -32000000 by decide), b.positive (-32000001)]

end
end SFM.BaseField
