module

public import SFM.Budget
public import Mathlib.Data.Finset.Max

/-!
# Finite lists of experiments at a checked history

The gains refer to prospective experiments at the ordinary posterior. A
deterministic choice still permits queries and biased coins within the
experiment. Mixtures use probabilities fixed before that experiment starts.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset
noncomputable section

variable {E I : Type*}

def rate (s : Budget.Scale) : ℝ := s.p 64 / s.n

theorem rate_pos (s : Budget.Scale) : 0 < rate s :=
  div_pos (s.positive _) (zero_lt_one.trans_le s.one_le)

structure Tests (E : Type*) where
  allowance : E → ℕ
  gain : E → ℝ

namespace Tests
variable (T : Tests E) (s : Budget.Scale)

def profitable (e : E) : Prop := rate s * T.allowance e < T.gain e

def quiet : Prop := ∀ e, T.gain e ≤ rate s * T.allowance e

def admissible : Prop := ∀ e, 1 ≤ T.allowance e ∧ (T.allowance e : ℝ) ≤ s.n ^ 2

theorem choice (ha : T.admissible s) (h : ¬T.quiet s) :
    ∃ e, 1 ≤ T.allowance e ∧ (T.allowance e : ℝ) ≤ s.n ^ 2 ∧ T.profitable s e := by
  by_contra hn
  exact h fun e => le_of_not_gt fun ht => hn ⟨e, (ha e).1, (ha e).2, ht⟩

/-- A common bound on the gain of each deterministic setting also holds
for any finite randomization among those settings. -/
theorem quiet_mixture (hq : T.quiet s) (A : Finset I) (w : I → ℝ)
    (e : I → E) (hw : ∀ i ∈ A, 0 ≤ w i) :
    ∑ i ∈ A, w i * T.gain (e i) ≤ rate s * ∑ i ∈ A, w i * T.allowance (e i) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hq _) (hw i hi)

theorem quiet_bound (hq : T.quiet s) (A : Finset I) (w : I → ℝ)
    (e : I → E) (hw : ∀ i ∈ A, 0 ≤ w i)
    (hs : ∑ i ∈ A, w i = 1) {Q : ℝ}
    (hc : ∀ i ∈ A, (T.allowance (e i) : ℝ) ≤ Q) :
    ∑ i ∈ A, w i * T.gain (e i) ≤ rate s * Q := by
  refine (T.quiet_mixture s hq A w e hw).trans
    (mul_le_mul_of_nonneg_left ?_ (rate_pos s).le)
  calc
    _ ≤ ∑ i ∈ A, w i * Q :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)
    _ = Q := by rw [← sum_mul, hs, one_mul]

end Tests

end
end SFM.LiveProgress
