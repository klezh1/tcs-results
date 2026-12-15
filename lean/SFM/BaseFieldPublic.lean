module

public import SFM.BaseFieldSelection
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

/-!
# Trial draws from the public dyadic probabilities alone

After acceptance and activation are known, give each accepted piece
its comparison mass divided by the activation. The normalizer is at
least one. Thus the expected activated comparison energy can only
decrease. This version needs no ratio coin for the threshold draw.
-/

@[expose] public section
namespace SFM.BaseField
open Finset SlabSlack
open scoped Classical
noncomputable section

namespace Profile
variable {X : Type*} (P : Profile X) {d r : ℕ} {V : X → ℝ} {B : ℝ}

def publicWeight (d : ℕ) (x : X) :=
  if x ∈ P.μ.support ∧ P.accept x then P.μ.prob x / P.p d x else 0

def norm (d : ℕ) := ∑ x ∈ P.μ.support, P.publicWeight d x

theorem p_pos (d : ℕ) (x : X) : 0 < P.p d x := (activation_range _ _ _).1

theorem public_nn (d : ℕ) (x : X) : 0 ≤ P.publicWeight d x := by
  unfold publicWeight
  split
  · next h => exact div_nonneg (P.μ.nonneg _ h.1) (P.p_pos _ _).le
  · exact le_rfl

theorem norm_lower (hd : P.Covers d) : 1 ≤ P.norm d := by
  have hu (x : X) (hx : x ∈ P.μ.support) :
      2 * P.draw.prob x ≤ P.publicWeight d x + P.μ.prob x := by
    by_cases ha : P.accept x
    · rw [publicWeight, ite_eq_left (And.intro hx ha)]
      exact ((le_div_iff₀ (P.p_pos _ _)).mpr (P.correction hd hx ha)).trans
        (le_add_of_nonneg_right (P.μ.nonneg _ hx))
    · exact (P.reject_charge hx ha).trans (le_add_of_nonneg_left (P.public_nn _ _))
  have h := sum_le_sum hu
  rw [← mul_sum, sum_add_distrib, P.μ.mass] at h
  have he : (∑ x ∈ P.μ.support, P.draw.prob x) = 1 := P.draw.mass
  rw [he] at h
  unfold norm
  linarith

theorem norm_upper (hd : P.Covers d) : P.norm d ≤ 4 := by
  have hu (x : X) (hx : x ∈ P.μ.support) :
      P.publicWeight d x ≤ 4 * P.draw.prob x := by
    by_cases ha : P.accept x
    · rw [publicWeight, ite_eq_left (And.intro hx ha), div_le_iff₀ (P.p_pos _ _)]
      apply le_of_mul_le_mul_right _ P.positive
      have hr : P.b / 2 ≤ P.p d x * P.twice x :=
        (activation_bounds P.positive.le ha (hd x hx)).1
      have h := mul_le_mul_of_nonneg_left hr (P.μ.nonneg _ hx)
      have he := congrArg (P.p d x * ·) (P.draw_mass x)
      linarith only [h, he]
    · rw [publicWeight, ite_eq_right (fun h => ha h.2)]
      exact mul_nonneg (by norm_num) (P.draw.nonneg x hx)
  have h := sum_le_sum hu
  rw [← mul_sum, show (∑ x ∈ P.μ.support, P.draw.prob x) = 1 from P.draw.mass,
    mul_one] at h
  exact h

def publicDraw (hd : P.Covers d) : Law X where
  support := P.μ.support
  prob x := P.publicWeight d x / P.norm d
  nonneg x _ := div_nonneg (P.public_nn d x) (zero_le_one.trans (P.norm_lower hd))
  mass := by
    rw [← sum_div]
    exact div_self (zero_lt_one.trans_le (P.norm_lower hd)).ne'

private theorem law_ext {μ ν : Law X} (h : μ.support = ν.support) (hp : μ.prob = ν.prob) :
    μ = ν := by
  cases μ
  cases ν
  simp_all only

/-- Equality of the public laws needs acceptance and activation bits
only for the support of the comparison law. -/
theorem public_congr {Q : Profile X} (hd : P.Covers d) (hd' : Q.Covers d)
    (hμ : P.μ = Q.μ) (ha : ∀ x ∈ P.μ.support, P.accept x ↔ Q.accept x)
    (hp : ∀ x ∈ P.μ.support, P.accept x → P.p d x = Q.p d x) :
    P.publicDraw hd = Q.publicDraw hd' := by
  have hw : P.publicWeight d = Q.publicWeight d := by
    funext x
    unfold publicWeight
    rw [← hμ]
    by_cases hx : x ∈ P.μ.support
    · by_cases h : P.accept x
      · simp [hx, h, (ha x hx).mp h, hp x hx h]
      · simp [hx, h, ← ha x hx]
    · simp [hx]
  apply law_ext
  · change P.μ.support = Q.μ.support
    rw [hμ]
  · funext x
    simp only [publicDraw, norm, hμ, hw]

theorem public_draw_bound (hd : P.Covers d) (x : X) :
    (P.publicDraw hd).prob x ≤ P.publicWeight d x :=
  div_le_self (P.public_nn d x) (P.norm_lower hd)

theorem public_one (hd : P.Covers d) (hB : 0 < B)
    (hv : ∀ x ∈ P.μ.support, 0 ≤ V x) (havg : P.μ.mean V ≤ B) :
    (P.publicDraw hd).mean (P.bad d V B) ≤ 1 / 2 := by
  apply le_of_mul_le_mul_right _ (show 0 < 2 * B by positivity)
  rw [show (1 : ℝ) / 2 * (2 * B) = B by ring]
  apply le_trans _ havg
  rw [Law.mean, sum_mul, Law.mean]
  refine sum_le_sum fun x hx => ?_
  change x ∈ P.μ.support at hx
  by_cases hg : P.good d V B x
  · rw [bad, ite_eq_left hg, mul_zero, zero_mul]
    exact mul_nonneg (P.μ.nonneg _ hx) (hv x hx)
  rw [bad, ite_eq_right hg, mul_one]
  apply le_trans (mul_le_mul_of_nonneg_right (P.public_draw_bound hd x) (by positivity))
  by_cases ha : P.accept x
  · have hu : 2 * B ≤ P.p d x * V x := le_of_not_ge fun hh => hg ⟨ha, hh⟩
    rw [publicWeight, ite_eq_left (And.intro hx ha)]
    apply le_trans (mul_le_mul_of_nonneg_left hu
      (div_nonneg (P.μ.nonneg _ hx) (P.p_pos _ _).le))
    rw [← mul_assoc, div_mul_cancel₀ _ (P.p_pos _ _).ne']
  · rw [publicWeight, ite_eq_right (fun h => ha h.2), zero_mul]
    exact mul_nonneg (P.μ.nonneg _ hx) (hv x hx)

theorem public_amplified (hd : P.Covers d) (hB : 0 < B)
    (hv : ∀ x ∈ P.μ.support, 0 ≤ V x) (havg : P.μ.mean V ≤ B) (r : ℕ) :
    (trials (P.publicDraw hd) r).mean (P.failed d V B) ≤ (1 / 2 : ℝ) ^ r := by
  have he : (P.failed d V B : (Fin r → X) → ℝ) =
      (fun t => ∏ i, P.bad d V B (t i)) := funext P.failure_product
  rw [he, trials_product]
  have hn : 0 ≤ (P.publicDraw hd).mean (P.bad d V B) := by
    refine sum_nonneg fun x hx => mul_nonneg ((P.publicDraw hd).nonneg x hx) ?_
    unfold bad
    split <;> simp
  exact pow_le_pow_left₀ hn (P.public_one hd hB hv havg) _

end Profile
end
end SFM.BaseField
