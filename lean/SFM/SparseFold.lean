module
public import SFM.SparseFields
import Mathlib.Tactic.Positivity

/-!
# Sparse folds with a fixed exterior orientation

The sign is reversed at the initial fold and positive thereafter.
On every retained fold the exterior has value R/4. Strict opposite
signs give separation before the plateau map, and an additional
two-tick gap after rounding.
-/

@[expose] public section
namespace SFM.Sparse
open BaseField Finset
noncomputable section

variable {α : Type*} {E : Finset α} {he : E.Nonempty}
  {l : α → α → ℝ} {x : α → ℝ} {n k : ℕ} {a ε ζ : ℝ}

def period (ζ : ℝ) (n k : ℕ) := 2 * span ζ (n-k)

def phase (ε ζ : ℝ) (n : ℕ) (x : α → ℝ) (k : ℕ) :=
  if k = 0 then -angle ε ζ n x k else angle ε ζ n x k

theorem phase_center (ε ζ : ℝ) (n : ℕ) (x : α → ℝ) (k : ℕ) :
    Folds.Recenter (field ε ζ n x k) (phase ε ζ n x k) := by
  refine ⟨-(span ζ (n-k) / 2), ?_⟩
  unfold phase
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem phase_abs (ε ζ : ℝ) (n : ℕ) (x : α → ℝ) (k : ℕ) (i : α) :
    |phase ε ζ n x k i| = |offset ε ζ n (x i) k| := by
  unfold phase
  split
  · rw [Pi.neg_apply, abs_neg]; rfl
  · rfl

theorem phase_sub (ε ζ : ℝ) (n : ℕ) (x : α → ℝ) (k : ℕ) (i j : α) :
    |phase ε ζ n x k i - phase ε ζ n x k j| =
    |field ε ζ n x k i - field ε ζ n x k j| := by
  unfold phase
  split
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    unfold angle offset
    rw [sub_sub_sub_cancel_right]; rfl
  · unfold angle offset
    rw [sub_sub_sub_cancel_right]; rfl

theorem period_pos (hζ : 0 < ζ) (n k : ℕ) : 0 < period ζ n k :=
  mul_pos zero_lt_two (span_pos hζ _)

theorem period_fine (hζ : 0 < ζ) (hk : k < n) : 4 * ζ ≤ period ζ n k := by
  have h := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n-(k+1))) hζ.le
  rw [period, show n-k = n-(k+1)+1 by omega, span_succ, span]
  linarith only [h]

/-- Conditions common to all retained folds of a rounded field. -/
structure Fold (E : Finset α) (he : E.Nonempty) (l : α → α → ℝ)
    (a ε ζ : ℝ) (n : ℕ) (x : α → ℝ) : Prop extends Input E he l a ζ n x where
  positive : 0 < ε
  lt_one : ε < 1
  tick : 0 < ζ
  stretch : (n : ℝ) * ε ≤ 1/2

theorem Grid.fold {s : Budget.Scale} {m d : ℕ} {r : ℝ}
    [Fintype α] (g : Grid s m (Fintype.card α) r a ε ζ d) (j : HeightIndex m)
    (h : Input E he l a ζ (d+j) x) :
    Fold E he l a ε ζ (d+j) x :=
  ⟨h, g.positive, g.lt_one, g.tick.pos, g.small j⟩

namespace Fold

variable (h : Fold E he l a ε ζ n x)
include h

theorem next (hk : k ≤ n) :
    field ε ζ n x (k+1) = Folds.magnitude (phase ε ζ n x k) := by
  funext i
  rw [Folds.magnitude, phase_abs]
  exact folded_next h.positive.le h.lt_one h.tick (h.range i).1 (h.range i).2 hk

theorem range_at (hk : k ≤ n) (i : α) :
    0 ≤ field ε ζ n x k i ∧ field ε ζ n x k i ≤ span ζ (n-k) := by
  obtain ⟨hl, hu⟩ := walk_range h.positive.le h.lt_one h.tick (h.range i).1 (h.range i).2 hk
  rw [field, folded, ite_eq_left hk]
  exact ramp_range h.positive.le h.lt_one h.tick hl hu

theorem lattice (hk : k ≤ n) (i : α) :
    ∃ m : ℕ, m ≤ 2^(n-k) ∧ field ε ζ n x k i = (m : ℝ) * ζ := by
  obtain ⟨hl, hu⟩ := walk_range h.positive.le h.lt_one h.tick (h.range i).1 (h.range i).2 hk
  rw [field, folded, ite_eq_left hk]
  exact ramp_lattice h.positive.le h.lt_one h.tick hl hu

theorem bound (hk : k ≤ n) (i : α) :
    |phase ε ζ n x k i| ≤ period ζ n k / 4 := by
  rw [phase_abs, period]
  linarith only [offset_abs h.positive.le h.lt_one h.tick (h.range i).1 (h.range i).2 hk]

theorem fixes (hk : k ≤ n) {i : α} (hi : i ∈ E) :
    phase ε ζ n x k i = period ζ n k / 4 := by
  induction k with
  | zero =>
    unfold phase
    rw [ite_eq_left rfl, Pi.neg_apply, angle, offset, folded_start, h.exterior i hi,
      (ramp_endpoints h.lt_one h.tick _).1, period]
    ring
  | succ k ih =>
    have hp := period_pos h.tick n k
    have hm : field ε ζ n x (k+1) i = period ζ n k / 4 := by
      rw [h.next (by omega), Folds.magnitude, ih (by omega), abs_of_pos (by positivity)]
    rw [phase, ite_eq_right (Nat.succ_ne_zero _)]
    change field ε ζ n x (k+1) i - span ζ (n-(k+1)) / 2 = _
    rw [hm, period, period, show n-k = n-(k+1)+1 by omega, span_succ]
    ring

theorem contracts (hk : k ≤ n) (i j : α) :
    |field ε ζ n x k i - field ε ζ n x k j| ≤
    |measured ε ζ n x i - measured ε ζ n x j| := by
  induction k with
  | zero => rw [field, field, folded_start, folded_start]; exact le_rfl
  | succ k ih =>
    rw [h.next (by omega), Folds.magnitude, Folds.magnitude]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans ((phase_sub _ _ _ _ _ _ _).le.trans
      (ih (by omega)))

theorem lip_at (hk : k ≤ n) (i j : α) :
    |field ε ζ n x k i - field ε ζ n x k j| ≤ 2*a*contract E he l i j + ζ :=
  (h.contracts hk i j).trans
    (h.toInput.lip' h.positive.le h.lt_one h.tick h.stretch i j)

theorem tick_gap (hk : k < n) {i : α} (hi : phase ε ζ n x k i ≠ 0) :
    ζ ≤ |phase ε ζ n x k i| := by
  obtain ⟨m, _, hm⟩ := h.lattice (show k+1 ≤ n from hk) i
  rw [h.next hk.le, Folds.magnitude] at hm
  have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at hm
    exact hi (abs_eq_zero.mp hm))
  rw [hm]
  exact le_mul_of_one_le_left h.tick.le (by exact_mod_cast hm')

theorem signs (hk : k < n) {i j : α}
    (hi : phase ε ζ n x k i < 0) (hj : 0 < phase ε ζ n x k j) :
    ε * period ζ n k < 4 * |x i - x j| ∧
    2 * ζ ≤ |phase ε ζ n x k i - phase ε ζ n x k j| := by
  constructor
  · rw [period]
    unfold phase at hi hj
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0] at hi hj
      rw [Pi.neg_apply, neg_lt_zero] at hi
      rw [Pi.neg_apply, neg_pos] at hj
      linarith only [opposite_gap h.positive.le h.lt_one h.tick h.stretch
        (h.range i).1 (h.range i).2 (h.range j).1 (h.range j).2 hk hi hj]
    · rw [ite_eq_right hk0] at hi hj
      rw [abs_sub_comm]
      linarith only [opposite_gap h.positive.le h.lt_one h.tick h.stretch
        (h.range j).1 (h.range j).2 (h.range i).1 (h.range i).2 hk hj hi]
  · have hi' := h.tick_gap hk hi.ne
    have hj' := h.tick_gap hk hj.ne'
    rw [abs_of_neg hi] at hi'
    rw [abs_of_pos hj] at hj'
    rw [abs_of_neg (sub_neg.mpr (hi.trans hj))]
    linarith only [hi', hj']

end Fold

end
end SFM.Sparse
