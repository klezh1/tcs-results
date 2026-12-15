module

public import SFM.BaseFieldExposure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sampling a threshold from a measured profile

This is the finite version of trial selection in Section 14. The comparison
law can include phase choices that depend on the threshold cell. The draw
tilts it by the measured profile. All decisions for accepting and rounding
use comparisons of the two measured masses with fixed dyadic coefficients.
Neither the comparison energy nor the later calibration events are used
in those decisions.
-/

@[expose] public section
namespace SFM.BaseField
open Finset SlabSlack
open scoped Classical
noncomputable section

/-- First exponent whose comparison succeeds, capped also off the valid branch. -/
def roundIndex (d : ℕ) (b z : ℝ) : ℕ :=
  if h : ∃ j : ℕ, j ≤ d ∧ z ≤ 2 ^ j * b then Nat.find h else d

/-- The probability used after accepting a trial with `z = 2 h H`. -/
def activation (d : ℕ) (b z : ℝ) : ℝ :=
  1 / 2 ^ roundIndex d b z

theorem roundIndex_le (d : ℕ) (b z : ℝ) : roundIndex d b z ≤ d := by
  unfold roundIndex
  split
  · next h => exact (Nat.find_spec h).1
  · exact le_rfl

theorem activation_range (d : ℕ) (b z : ℝ) :
    0 < activation d b z ∧ activation d b z ≤ 1 := by
  unfold activation
  exact ⟨by positivity, div_le_self zero_le_one (one_le_pow₀ one_le_two)⟩

theorem roundIndex_congr {d : ℕ} {b z b' z' : ℝ}
    (hc : ∀ j : ℕ, j ≤ d → (z ≤ 2 ^ j * b ↔ z' ≤ 2 ^ j * b')) :
    roundIndex d b z = roundIndex d b' z' := by
  have he : (fun j : ℕ => j ≤ d ∧ z ≤ 2 ^ j * b) =
      (fun j : ℕ => j ≤ d ∧ z' ≤ 2 ^ j * b') := by
    funext j
    by_cases hj : j ≤ d
    · simp [hj, hc j hj]
    · simp [hj]
  let first (P : ℕ → Prop) [DecidablePred P] [Decidable (∃ j, P j)] :=
    if h : ∃ j, P j then Nat.find h else d
  have ha : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
      [Decidable (∃ j, P j)] [Decidable (∃ j, Q j)], P = Q → first P = first Q := by
    intro P Q _ _ _ _ eq
    subst Q
    congr
  exact ha _ _ he

theorem activation_congr {d : ℕ} {b z b' z' : ℝ}
    (hc : ∀ j : ℕ, j ≤ d → (z ≤ 2 ^ j * b ↔ z' ≤ 2 ^ j * b')) :
    activation d b z = activation d b' z' := by
  rw [activation, activation, roundIndex_congr hc]

/-- Neither the exact ratio nor any bound on the magnitude of the
oracle entries is required by the rounding rule. -/
theorem activation_bounds {d : ℕ} {b z : ℝ} (hb : 0 ≤ b) (ha : b ≤ z) (hc : z ≤ 2 ^ d * b) :
    b / 2 ≤ activation d b z * z ∧ activation d b z * z ≤ b := by
  have hex : ∃ j : ℕ, j ≤ d ∧ z ≤ 2 ^ j * b := ⟨d, le_rfl, hc⟩
  rw [activation, roundIndex, dite_eq_left hex, one_div, inv_mul_eq_div]
  have hj := Nat.find_spec hex
  have hpos : (0 : ℝ) < 2 ^ Nat.find hex := by positivity
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hj.2)⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hz
  · rw [hz, pow_zero, mul_one]
    linarith only [ha, hb]
  · have hk : Nat.find hex - 1 < Nat.find hex := by omega
    have hp : 2 ^ (Nat.find hex - 1) * b < z :=
      lt_of_not_ge fun he => Nat.find_min hex hk ⟨hk.le.trans hj.1, he⟩
    rw [show (2 : ℝ) ^ Nat.find hex = 2 ^ (Nat.find hex - 1) * 2 by
      rw [← pow_succ, Nat.sub_add_cancel hz]]
    linarith only [hp]

variable {X : Type*}

/-- The base distribution gives threshold cells their length fraction.
It may refine a cell by any finite phase law. -/
structure Profile (X : Type*) where
  μ : Law X
  h : ℝ
  pos : 0 < h
  H : X → ℝ
  nonneg : ∀ x ∈ μ.support, 0 ≤ H x
  b : ℝ
  integral : μ.mean (fun x => h * H x) = b
  positive : 0 < b

namespace Profile
variable (P : Profile X)

def twice (x : X) := 2 * P.h * P.H x

def accept (x : X) := P.b ≤ P.twice x

def p (d : ℕ) (x : X) := activation d P.b (P.twice x)

/-- `d` places the last admissible dyadic threshold. -/
def Covers (d : ℕ) : Prop := ∀ x ∈ P.μ.support, P.twice x ≤ 2 ^ d * P.b

theorem rounded {d : ℕ} (hd : P.Covers d) {x : X} (hx : x ∈ P.μ.support)
    (ha : P.accept x) :
    P.b / 2 ≤ 2 * P.h * P.p d x * P.H x ∧ 2 * P.h * P.p d x * P.H x ≤ P.b := by
  simpa only [p, twice, mul_left_comm, mul_assoc, mul_comm] using
    activation_bounds P.positive.le ha (hd x hx)

/-- Choosing a threshold cell in proportion to its integrated mass
preserves the comparison law of phases within that cell. -/
def draw : Law X where
  support := P.μ.support
  prob x := P.μ.prob x * (P.h * P.H x) / P.b
  nonneg x hx := div_nonneg (mul_nonneg (P.μ.nonneg x hx)
    (mul_nonneg P.pos.le (P.nonneg x hx))) P.positive.le
  mass := by
    have he := P.integral
    unfold Law.mean at he
    simp only [div_eq_mul_inv, ← sum_mul, he]
    exact mul_inv_cancel₀ P.positive.ne'

theorem draw_mass (x : X) :
    2 * P.draw.prob x * P.b = P.μ.prob x * P.twice x := by
  change 2 * (P.μ.prob x * (P.h * P.H x) / P.b) * P.b = _
  rw [mul_assoc, div_mul_cancel₀ _ P.positive.ne', twice]
  ring

theorem draw_positive {x : X} (ha : P.accept x)
    (hw : 0 < P.μ.prob x) : 0 < P.draw.prob x := by
  have h := P.positive.trans_le ha
  have ht := mul_pos hw h
  rw [← P.draw_mass] at ht
  exact pos_of_mul_pos_right (pos_of_mul_pos_left ht P.positive.le) (by norm_num)

/-- A lower bound on the total length of a constant-profile piece works
even when its phase distribution has arbitrarily small atomic weights. -/
theorem covers_of_pieces {d : ℕ} {T : X → Finset X}
    (hT : ∀ x ∈ P.μ.support, T x ⊆ P.μ.support)
    (he : ∀ x ∈ P.μ.support, ∀ y ∈ T x, P.H y = P.H x)
    (hm : ∀ x ∈ P.μ.support, 2 ≤ 2 ^ d * ∑ y ∈ T x, P.μ.prob y) : P.Covers d := by
  intro x hx
  have hz : 0 ≤ P.h * P.H x := mul_nonneg P.pos.le (P.nonneg x hx)
  calc
    _ = 2 * (P.h * P.H x) := by rw [twice, mul_assoc]
    _ ≤ (2 ^ d * ∑ y ∈ T x, P.μ.prob y) * (P.h * P.H x) :=
      mul_le_mul_of_nonneg_right (hm x hx) hz
    _ = 2 ^ d * ∑ y ∈ T x, P.μ.prob y * (P.h * P.H y) := by
      rw [mul_assoc, sum_mul]
      exact congrArg (_ * ·) (sum_congr rfl fun y hy => by rw [he x hx y hy])
    _ ≤ _ := by
      rw [← P.integral, Law.mean]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (hT x hx)
        (fun y hy _ => mul_nonneg (P.μ.nonneg y hy) (mul_nonneg P.pos.le (P.nonneg y hy))))
        (by positivity)

end Profile
end
end SFM.BaseField
