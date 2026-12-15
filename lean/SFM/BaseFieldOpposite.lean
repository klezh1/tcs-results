module

public import SFM.BaseFieldSeparation
public import SFM.BaseFieldContact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From an opposite pair in a measured rectangle to a contact

Strictness at a right endpoint is essential on the missing side of
each mask. It rules out both a pair lying in one plateau and a spurious
contact at zero displacement. At the terminal tick the metric floor
replaces the plateau argument.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Widths Folds
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {q φ : α → ℝ}
  {i j : α} {ε ζ A h θ : ℝ} {n k : ℕ}

def Plus (q φ : α → ℝ) (θ : ℝ) :=
  upperSet (q+φ) θ \ upperSet (q-φ) θ

def Minus (q φ : α → ℝ) (θ : ℝ) :=
  upperSet (q-φ) θ \ upperSet (q+φ) θ

theorem pair_signs (hi : i ∈ Plus q φ θ) (hj : j ∈ Minus q φ θ) :
    0 < φ i ∧ φ j < 0 ∧ |q i - q j| ≤ |φ i| + |φ j| := by
  simp only [Plus, Minus, mem_sdiff, mem_upperSet, Pi.add_apply, Pi.sub_apply, not_le] at hi hj
  have h1 : 0 < φ i := by linarith
  have h2 : φ j < 0 := by linarith
  refine ⟨h1,h2,?_⟩
  rw [abs_of_pos h1, abs_of_neg h2, abs_le]
  constructor <;> linarith

theorem profile_pair {f : Finset α → ℝ}
    (hp : 0 < profile f q φ θ) :
    (Plus q φ θ).Nonempty ∧ (Minus q φ θ).Nonempty := by
  have hn : (Plus q φ θ).Nonempty := by
    by_contra! h
    unfold Plus at h
    rw [profile, gap_mass, h] at hp
    simp [Interleave.mass] at hp
  have hn' : (Minus q φ θ).Nonempty := by
    by_contra! h
    unfold Minus at h
    rw [profile, gap_mass, h] at hp
    simp [Interleave.mass] at hp
  exact ⟨hn,hn'⟩

omit [Fintype α] [DecidableEq α] in
theorem opposite_price {x y d : ℝ} (he : 0 < ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hn : (n : ℝ) * ε ≤ 1 / 2)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hy : 0 ≤ y) (hy' : y ≤ span ζ n)
    (hk : k ≤ n) (hp : 0 < offset ε ζ n x k) (hm : offset ε ζ n y k < 0)
    (hA : 1 ≤ A) (hl : |x-y| ≤ A*d) (hd : d = 0 ∨ ζ ≤ d) :
    2 * span ζ (n-k) ≤ (4 * A / ε) * d := by
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  rcases hk.eq_or_lt with rfl | hk
  · rcases hd with rfl | hd
    · rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hl
      rw [hl] at hp
      exact (hp.not_ge hm.le).elim
    rw [Nat.sub_self, span_zero]
    linarith only [(le_mul_of_one_le_left (hζ.le.trans hd) hA), hd, hζ,
      mul_le_of_le_one_right hζ.le hε.le]
  · linarith only [opposite_gap he.le hε hζ hn hx hx' hy hy' hk hp hm, hl]

variable {μ : α → α → ℝ}

theorem pair_price (S : Stratum μ (span ζ n) A) (z : RampSlot (Fintype.card α))
    (he : 0 < ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hn : (n : ℝ) * ε ≤ 1 / 2) (hk : k ≤ n) (hA : 1 ≤ A)
    (hd : μ i j = 0 ∨ ζ ≤ μ i j)
    (hi : i ∈ Plus q (angle ε ζ n (S.raw z) k) θ)
    (hj : j ∈ Minus q (angle ε ζ n (S.raw z) k) θ) :
    |q i - q j| ≤ span ζ (n-k) ∧ 2 * span ζ (n-k) ≤ (4 * A / ε) * μ i j := by
  obtain ⟨h₁, h₂, hh⟩ := pair_signs hi hj
  obtain ⟨hu,hu'⟩ := S.raw_range (span_pos hζ n).le z i
  obtain ⟨hv,hv'⟩ := S.raw_range (span_pos hζ n).le z j
  refine ⟨?_, opposite_price he hε hζ hn hu hu' hv hv' hk h₁ h₂ hA
    (S.raw_lip (zero_le_one.trans hA) z i j) hd⟩
  unfold angle at hh
  linarith only [hh, offset_abs he.le hε hζ hu hu' hk, offset_abs he.le hε hζ hv hv' hk]

/-- The assumptions concern the underlying price metric, before shifting
or sampling a threshold. -/
theorem pair_contact (b : Budget.Scale) (S : Stratum μ (span ζ n) A)
    (z : RampSlot (Fintype.card α))
    (he : 0 < ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hn : (n : ℝ) * ε ≤ 1 / 2) (hk : k ≤ n) (hA : 1 ≤ A)
    (hd : μ i j = 0 ∨ ζ ≤ μ i j)
    (hi : i ∈ Plus q (angle ε ζ n (S.raw z) k) θ)
    (hj : j ∈ Minus q (angle ε ζ n (S.raw z) k) θ)
    {a a' d C ν w : ℝ} (ha : a' ≤ a) (hd' : 0 ≤ d)
    (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hμ : μ i j ≤ C * price b a' d + ν * (|q i - q j| + w))
    (hs : 4 * A / ε * ν ≤ 1 / 4) (hw : 4 * A / ε * ν * w ≤ ζ / 2) :
    2 * span ζ (n-k) ≤ 2 * (4 * A / ε) * C * price b a d := by
  obtain ⟨hq,hh⟩ := pair_price S z he hε hζ hn hk hA hd hi hj
  have hp := span_pos hζ (n-k)
  have hn' : ζ ≤ span ζ (n-k) := by
    unfold span
    exact le_mul_of_one_le_left hζ.le (one_le_pow₀ one_le_two)
  have hcmp : price b a' d ≤ price b a d :=
    add_le_add (mul_le_mul_of_nonneg_right ha hd') le_rfl
  have hraw : μ i j ≤ C * price b a d + ν * (2 * span ζ (n-k) + w) :=
    hμ.trans (add_le_add (mul_le_mul_of_nonneg_left hcmp hC)
      (mul_le_mul_of_nonneg_left (by linarith) hν))
  exact absorb_contact b (by have := zero_le_one.trans hA; positivity)
    (by positivity) hh hraw hs (by linarith only [hw,hn'])

end
end SFM.BaseField
