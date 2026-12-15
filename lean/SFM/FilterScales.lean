module

public import SFM.FilterRefresh

/-!
# Parameter choices for conditional watches

The length of the journal and its construction do not enter this
calculation. The journal inequality and the bound on erased epochs are
used on the same finite run.
-/

@[expose] public section
namespace SFM.FilterTrigger

open Finset Resample Movement Information Ticks Budget
open scoped Classical
noncomputable section

variable (s : Scale)

/-- The smallest strictly positive joint disagreement is at least
half the conditional floor, since retention has mass at least 1/2. -/
def jointFloor := s.p (-32000064) / 2

theorem jointFloor_pos : 0 < jointFloor s := half_pos (s.positive _)

theorem ratio_cost :
    2 * (jointFloor s + s.p (-31360000)) ≤ jointFloor s * s.p 672000 := by
  rw [jointFloor, div_mul_eq_mul_div, s.mul, show (-32000064:ℤ) + 672000 = -31328064 by decide]
  linarith [s.mono (show (-32000064:ℤ) ≤ -31360000 by decide),
    s.step_le (show (-31360000:ℤ) < -31328064 by decide), s.nn (-31360000)]

theorem scale_price {g d : ℝ} (hg : jointFloor s ≤ g)
    (hd : d ≤ 2 * (g + s.p (-31360000))) : d ≤ g * s.p 672000 := by
  have hs := s.step_le (show (0:ℤ) < 672000 by decide)
  rw [s.pzero] at hs
  have hp := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ s.p 672000 - 2 by linarith)
  linarith [ratio_cost s]

theorem trigger_rate :
    36 * s.p 672000 / s.p (-960000) ^ 2 = 36 * s.p 2592000 := by
  rw [div_eq_iff (pow_pos (s.positive _) 2).ne', mul_assoc, sq, s.mul, s.mul]
  norm_num

theorem deletion_rate :
    2 / (s.p (-960000) * jointFloor s) = 4 * s.p 32960064 := by
  rw [div_eq_iff (mul_pos (s.positive _) (jointFloor_pos s)).ne', jointFloor, ← mul_div_assoc,
    ← mul_div_assoc, mul_assoc, s.mul, s.mul,
    show (32960064:ℤ) + (-960000 + -32000064) = 0 by decide, s.pzero]
  norm_num

theorem scale_count {I B : ℝ}
    (hi : I ≤ s.p 1 * (s.p 32000000 + s.p 31360000 * B)) (hB : B ≤ s.p 544000) :
    (36 * s.p 672000 / s.p (-960000) ^ 2) * I +
    (2 / (s.p (-960000) * jointFloor s)) * B ≤ s.p 34592005 := by
  have h₁ : I ≤ s.p 32000002 := by
    have h := s.combine (b := 31360000) (c := 32000000) hB (by decide)
    refine hi.trans (s.combine (a := 32000001) ?_ (by decide))
    linarith [s.step_le (show (32000000:ℤ) < 32000001 by decide), s.nn 32000000]
  have h₂ := s.combine (b := 2592000) (c := 34592002) h₁ (by decide)
  have h₃ := s.combine (b := 32960064) (c := 34592002) hB (by decide)
  rw [trigger_rate, deletion_rate, mul_assoc, mul_assoc 4]
  linarith [s.step_le (show (34592002:ℤ) < 34592003 by decide),
    s.step_le (show (34592003:ℤ) < 34592005 by decide), s.nn 34592002]

variable {Ω T ι ε : Type*} [Fintype Ω] [Fintype ι] [Fintype ε]
    {H : History Ω T} (u v : ι → Stop H) (erase : ε → Ω → Option ℕ)
    {L U : Type*} [Fintype L] [Fintype U] {X : L → Ω → Bool}
    {N : ℕ} (d : U → ℝ) (J : ∀ l, Journal H X N (d l))

/-- There is room for a sum of the other reset charges within the
overall allowance with exponent 34,624,000 in these units. -/
theorem refresh_scaled {b n : ℝ}
    (hd : ∀ l, 0 < d l) (hb : 0 < b) (hn : 0 < n)
    (hu : ∀ i x, (u i).time x ≤ (v i).time x) (sep : Separate H u v)
    (Tg D : ι → Ω → Prop)
    (hep : ∀ i a, 0 < H.μ.p a → D i a → ∃ e, during u v erase i e a)
    (ht : ∀ i a, 0 < H.μ.p a → Tg i a →
      Nonempty (Trigger d J (u i) (v i) a (D i) (s.p 672000) (jointFloor s) (s.p (-960000))))
    (hi : ∑ i, avg H.μ (Journal.comparison d J b n (u i) (v i)) ≤
      s.p 1 * (s.p 32000000 + s.p 31360000 * Journal.erasureMass H erase))
    (hB : Journal.erasureMass H erase ≤ s.p 544000) :
    ∑ i, prob H.μ.p (Tg i) ≤ s.p 34592005 := by
  have hs : s.p (-960000) ≤ 1 := by
    linarith [s.small (show (-960000:ℤ) < 0 by decide)]
  exact (refresh u v erase d J hd hb hn (s.nn 672000) (jointFloor_pos s)
    (s.positive (-960000)) hs hu sep Tg D hep ht).trans (scale_count s hi hB)

end
end SFM.FilterTrigger
