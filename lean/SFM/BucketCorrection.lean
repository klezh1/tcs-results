module

public import SFM.BucketProposal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp

/-!
# Truncated geometric correction and the fixed-magnitude coin

A retry tests the actual missed-search event on a fresh assignment. Count
the first negative test, stopping at the prescribed truncation. This file
proves the resulting expectation and a pathwise statement about the sign
of every nonzero output, including on an invalid calibration.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SampleGrid SampleGrid.Program

noncomputable section

variable {α β γ Ω : Type*}

/-- A predicate holding along both outcomes of every binary coin, for the
specified table. Even branches of probability zero are included. -/
def Every (f : Finset α → ℝ) (P : β → Prop) : Program α β → Prop
  | .done z => P z
  | .ask S k => Every f P (k (f S))
  | .toss _ _ left right => Every f P left ∧ Every f P right

theorem every_bind (f : Finset α → ℝ) (P : γ → Prop) (p : Program α β)
    (k : β → Program α γ) (h : ∀ z, Every f P (k z)) : Every f P (bind k p) := by
  induction p with
  | done x => exact h x
  | ask S l ih => exact ih _
  | toss p hp left right hl hr => exact ⟨hl, hr⟩

theorem every_uniform [Fintype Ω] (f : Finset α → ℝ) (P : γ → Prop) {z : γ} (hz : P z)
    (k : Ω → Program α γ) (h : ∀ ω, Every f P (k ω)) : Every f P (uniform z k) := by
  unfold uniform
  induction (univ : Finset Ω).toList with
  | nil => exact hz
  | cons w l ih => exact ⟨h w, ih⟩

/-- Number of independent tests through the first false answer, capped at `J`. -/
def countTests (test : Program α Bool) : ℕ → Program α ℕ
  | 0 => .done 0
  | n + 1 => bind (fun x => if x then
      bind (fun k => .done (k + 1)) (countTests test n) else .done 1) test

theorem countTests_bound (f : Finset α → ℝ) (test : Program α Bool) (J : ℕ) :
    Every f (fun k => k ≤ J) (countTests test J) := by
  have lift (p : Program α ℕ) (n : ℕ) (h : Every f (fun k => k ≤ n) p) :
      Every f (fun k => k ≤ n + 1) (bind (fun k => .done (k + 1)) p) := by
    induction p with
    | done x => exact Nat.succ_le_succ h
    | ask S k ih => exact ih _ h
    | toss p hp l r hl hr => exact ⟨hl h.1, hr h.2⟩
  induction J with
  | zero => exact le_rfl
  | succ n ih =>
    rw [countTests]
    apply every_bind
    intro x
    cases x
    · exact Nat.succ_pos n
    · exact lift _ n ih

/-- Testing any affine function on the reachable counts gives the exact
truncated geometric expectation. This also permits a subsequent coin. -/
theorem mean_countTests {f : Finset α → ℝ} {test : Program α Bool} {p : ℝ}
    (h : ∀ g, mean f g test = p * g true + (1 - p) * g false)
    (J : ℕ) (g : ℕ → ℝ) (a c : ℝ) (hg : ∀ k ≤ J, g k = a * k + c) :
    mean f g (countTests test J) = a * (∑ k ∈ range J, p ^ k) + c := by
  induction J generalizing g c with
  | zero => simp [countTests, mean, hg 0 le_rfl]
  | succ n ih =>
    rw [countTests, mean_bind, h, geom_sum_succ]
    have hn (k : ℕ) (hk : k ≤ n) : g (k + 1) = a * k + (a + c) := by
      rw [hg _ (Nat.succ_le_succ hk), Nat.cast_succ]
      ring
    simp only [Bool.false_eq_true, ↓reduceIte, mean_bind, mean]
    rw [ih (fun k => g (k + 1)) (a + c) hn, hg 1 (Nat.succ_pos n), Nat.cast_one]
    ring

/-- Absence or a single label together with its sign. -/
abbrev Mark (α : Type*) := Option (α × Bool)

def agrees (y : α → ℝ) : Mark α → Prop
  | none => True
  | some (i,t) => y i ≠ 0 ∧ t = decide (0 < y i)

def coin (i : α) (C a y : ℝ) : Program α (Mark α) :=
  if a * |y| ≤ C then
    .toss (fraction (a * |y|) C) (fraction_valid _ _)
      (.done (some (i, decide (0 < y)))) (.done none)
  else .done none

variable [DecidableEq α]

/-- Decode with the same size on every branch. -/
def value (C : ℝ) (i : α) : Mark α → ℝ
  | none => 0
  | some (j,t) => if j = i then (if t then C else -C) else 0

theorem mean_coin (f : Finset α → ℝ) (i : α) {C a y : ℝ} (ha : 0 ≤ a) (hc : a * |y| ≤ C) :
    mean f (value C i) (coin i C a y) = a * y := by
  have h := mass_mul_fraction (mul_nonneg ha (abs_nonneg y)) hc
  rw [coin, ite_eq_left hc, mean, mean, mean]
  by_cases hy : 0 < y
  · simp only [value, ↓reduceIte, decide_eq_true hy, mul_zero, add_zero]
    rw [abs_of_pos hy] at h ⊢
    rwa [mul_comm]
  · simp only [value, ↓reduceIte, decide_eq_false hy, Bool.false_eq_true, mul_zero, add_zero]
    rw [abs_of_nonpos (le_of_not_gt hy)] at h ⊢
    linarith only [h]

theorem mean_coin_other (f : Finset α → ℝ) {i j : α} (hji : j ≠ i) (C a y : ℝ) :
    mean f (value C i) (coin j C a y) = 0 := by
  unfold coin
  split <;> simp [mean, value, hji]

variable [Fintype α] {m J L : ℕ} {f : Finset α → ℝ} {r : α ↪ ℕ} {D M b : ℝ}

/-- Universal absolute magnitude for a calibrated sample. -/
def cap (L J : ℕ) (M : ℝ) : ℝ := 512 * (L : ℝ) * (J : ℝ) ^ 2 * M

/-- The coefficient before taking the final coin. -/
def multiplier (J m k : ℕ) : ℝ := 2 * (J : ℝ) * m * k

theorem multiplier_bound (hmb : (m : ℝ) * b = 128 * L * M) {y : ℝ} (hy : |y| ≤ 2 * b)
    {k : ℕ} (hk : k ≤ J) : multiplier J m k * |y| ≤ cap L J M := by
  calc
    _ ≤ multiplier J m J * (2 * b) := by
      refine mul_le_mul ?_ hy (abs_nonneg _) (by unfold multiplier; positivity)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity)
    _ = 4 * (J : ℝ) ^ 2 * (m * b) := by unfold multiplier; ring
    _ = _ := by rw [hmb, cap]; ring

def corrected (r : α ↪ ℕ) (L m J : ℕ) (b M : ℝ) (i : α) (y : ℝ) : Program α (Mark α) :=
  bind (fun k => coin i (cap L J M) (multiplier J m k) y)
    (countTests (retry r L m b i) J)

theorem mean_corrected [NeZero m] (hmb : (m : ℝ) * b = 128 * L * M)
    (r : α ↪ ℕ) (f : Finset α → ℝ) (J : ℕ) (i : α) {y : ℝ} (hy : |y| ≤ 2 * b) :
    mean f (value (cap L J M) i) (corrected r L m J b M i y) =
      (2 * (J : ℝ) * m * y) *
        ∑ k ∈ range J, failure r f (reference r f) L m b i ^ k := by
  rw [corrected, mean_bind]
  have ht := fun g => mean_retry (m := m) f g r L b i
  refine (mean_countTests ht J _ (2 * (J : ℝ) * m * y) 0 ?_).trans (add_zero _)
  intro k hk
  rw [mean_coin _ _ (by unfold multiplier; positivity) (multiplier_bound hmb hy hk),
    multiplier]
  ring

/-- The price range is tested at the proposed coordinate only. -/
def finish (r : α ↪ ℕ) (L m J : ℕ) (b M : ℝ) : Option α → Program α (Mark α)
  | none => .done none
  | some i => bind (fun y => if b < |y| ∧ |y| ≤ 2 * b
    then corrected r L m J b M i y else .done none) (readPrice r i)

theorem finish_other (r : α ↪ ℕ) (f : Finset α → ℝ) (L m J : ℕ) (b M : ℝ)
    {i j : α} (hj : j ≠ i) :
    mean f (value (cap L J M) i) (finish r L m J b M (some j)) = 0 := by
  rw [finish, mean_bind, mean_price]
  split
  · simp only [corrected, mean_bind, mean_coin_other f hj, mean_zero]
  · rfl

theorem finish_agrees (r : α ↪ ℕ) (f : Finset α → ℝ) (L m J : ℕ) (b M : ℝ)
    (o : Option α) : Every f (agrees (reference r f)) (finish r L m J b M o) := by
  cases o with
  | none => exact True.intro
  | some i =>
    change Every f (agrees (reference r f))
      (if b < |reference r f i| ∧ |reference r f i| ≤ 2 * b
        then corrected r L m J b M i (reference r f i) else .done none)
    split
    · next hi =>
      have hn : reference r f i ≠ 0 := by
        intro hz
        rw [hz, abs_zero] at hi
        linarith only [hi.1, hi.2]
      rw [corrected]
      apply every_bind
      intro k
      unfold coin
      split
      · exact ⟨⟨hn, rfl⟩, True.intro⟩
      · exact True.intro
    · exact True.intro

/-- Sample at a specified scale. A subsequent uniform mixture over `J` scales
cancels the factor `J` in the expectation. -/
def oneScale (r : α ↪ ℕ) (L m J : ℕ) (b M : ℝ) : Program α (Mark α) :=
  bind (finish r L m J b M) (proposal r L m b M)

theorem oneScale_agrees (r : α ↪ ℕ) (f : Finset α → ℝ) (L m J : ℕ) (b M : ℝ) :
    Every f (agrees (reference r f)) (oneScale r L m J b M) :=
  every_bind _ _ _ _ (finish_agrees r f L m J b M)

theorem Calibrated.oneScale_law [NeZero m] (h : Calibrated r f L D M)
    (hmb : (m : ℝ) * b = 128 * L * M) (J : ℕ) (i : α) :
    mean f (value (cap L J M) i) (oneScale r L m J b M) =
      if b < |reference r f i| ∧ |reference r f i| ≤ 2 * b then
        (J : ℝ) * reference r f i * (1 - failure r f (reference r f) L m b i ^ J)
      else 0 := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hle : 8 * L * M ≤ m * b := by
    rw [hmb]
    have hpos := h.positive
    linarith only [mul_nonneg (Nat.cast_nonneg L) hpos.le]
  rw [oneScale, mean_single _ _ _ i _ (by rfl) (fun _ hj => finish_other _ _ _ _ _ _ _ hj)]
  change mean f (hit i) (proposal r L m b M) * _ = _
  rw [h.proposal_law hle, finish, mean_bind, mean_price]
  unfold reference
  split
  · next hi =>
    rw [mean_corrected hmb _ _ _ _ hi.2, ← geom_sum_mul_neg]
    unfold reference
    field_simp
  · rw [mean, value, mul_zero]

end

end SFM.Bucket
