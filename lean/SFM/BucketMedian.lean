module

public import SFM.BucketTrials
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Median amplification for an interval of valid calibrations

Use the middle observation of an odd number of independent samples. An
invalid median needs a strict majority outside the interval. Testing the
fourth-base exponential of this count gives a product moment, hence an
explicit bound without a concentration theorem or asymptotic notation.
-/

@[expose] public section

namespace SFM.Bucket

open Finset Greedy SampleGrid SampleGrid.Program

noncomputable section

variable {α : Type*} {f : Finset α → ℝ} {n k : ℕ}

def invalid (a b x : ℝ) : ℕ := if a ≤ x ∧ x ≤ b then 0 else 1

def outside (a b x : ℝ) : ℝ := invalid a b x

theorem outside_nonneg (a b x : ℝ) : 0 ≤ outside a b x := Nat.cast_nonneg _

theorem outside_le (a b x : ℝ) : outside a b x ≤ below a x + above b x := by
  by_cases h : a ≤ x <;> by_cases g : x ≤ b <;> norm_num [outside, invalid, above, below, h, g]

/-- A descending rank, using any fixed resolution of ties. -/
def rankOf (x : Fin n → ℝ) : Fin n ≃ Fin n :=
  (exists_sorted x).choose.trans (finCongr (Fintype.card_fin _))

theorem rankOf_mono (x : Fin n → ℝ) {i j : Fin n} (h : rankOf x i ≤ rankOf x j) :
    x j ≤ x i := by
  rcases h.eq_or_lt with he | hlt
  · rw [(rankOf x).injective he]
  · exact (exists_sorted x).choose_spec i j hlt

def middle (k : ℕ) : Fin (2 * k + 1) := ⟨k, by omega⟩

def median (x : Fin (2 * k + 1) → ℝ) : ℝ :=
  x ((rankOf x).symm (middle k))

private theorem many_invalid {x : Fin n → ℝ} {a b : ℝ}
    (t : Fin (k + 1) → Fin n) (ht : Function.Injective t)
    (h : ∀ i, invalid a b (x (t i)) = 1) :
    k + 1 ≤ ∑ i, invalid a b (x i) := by
  calc
    _ = ∑ i ∈ univ.image t, invalid a b (x i) := by
      rw [sum_image ht.injOn]
      simp [h]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- A failed median forces at least `k+1` bad observations, with no
assumption that the observations have distinct values. -/
theorem median_count (x : Fin (2 * k + 1) → ℝ) (a b : ℝ)
    (h : ¬ (a ≤ median x ∧ median x ≤ b)) :
    k + 1 ≤ ∑ i, invalid a b (x i) := by
  by_cases ha : a ≤ median x
  · have hb : b < median x := lt_of_not_ge fun hz => h ⟨ha, hz⟩
    let t (i : Fin (k + 1)) : Fin (2 * k + 1) := ⟨i.val, by omega⟩
    have hin : Function.Injective t := fun _ _ he => Fin.ext (congrArg (fun z : Fin (2 * k + 1) => z.val) he)
    refine many_invalid ((rankOf x).symm ∘ t) ((rankOf x).symm.injective.comp hin) ?_
    intro i
    have hr : median x ≤ x (((rankOf x).symm ∘ t) i) := by
      apply rankOf_mono
      rw [Function.comp_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Nat.le_of_lt_succ i.isLt
    exact ite_eq_right (fun he => (hb.trans_le hr).not_ge he.2)
  · let t (i : Fin (k + 1)) : Fin (2 * k + 1) := ⟨k + i.val, by omega⟩
    have hin : Function.Injective t := by
      intro i j he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    refine many_invalid ((rankOf x).symm ∘ t) ((rankOf x).symm.injective.comp hin) ?_
    intro i
    have hr : x (((rankOf x).symm ∘ t) i) ≤ median x := by
      apply rankOf_mono
      rw [Function.comp_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Nat.le_add_right _ _
    exact ite_eq_right (fun he => ha (he.1.trans hr))

def draws (p : Program α ℝ) : (n : ℕ) → Program α (Fin n → ℝ)
  | 0 => .done Fin.elim0
  | n + 1 => bind (fun x => bind (fun v => .done (Fin.cons x v)) (draws p n)) p

theorem calls_draws {p : Program α ℝ} {q : ℕ} (h : Calls q p) (n : ℕ) :
    Calls (n * q) (draws p n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [draws, Nat.succ_mul, Nat.add_comm (n * q) q]
    apply Calls.bind h
    exact fun _ => Calls.bind (q' := 0) ih fun _ => True.intro

theorem every_draws {p : Program α ℝ} {P : ℝ → Prop} (h : Every f P p) (n : ℕ) :
    Every f (fun v => ∀ i, P (v i)) (draws p n) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [draws]
    refine every_then h fun x hx => every_then ih fun v hv => ?_
    rw [Every]
    intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using hv i

def medianOf (p : Program α ℝ) (k : ℕ) : Program α ℝ :=
  bind (fun x => .done (median x)) (draws p (2 * k + 1))

theorem calls_medianOf {p : Program α ℝ} {q : ℕ} (h : Calls q p) (k : ℕ) :
    Calls ((2 * k + 1) * q) (medianOf p k) :=
  Calls.bind (q' := 0) (calls_draws h _) fun _ => True.intro

theorem every_medianOf {p : Program α ℝ} {P : ℝ → Prop} (h : Every f P p) (k : ℕ) :
    Every f P (medianOf p k) :=
  every_then (every_draws h _) fun x hx => hx ((rankOf x).symm (middle k))

theorem moment_draws (f : Finset α → ℝ) (p : Program α ℝ) (a b : ℝ) (n : ℕ) :
    mean f (fun v => (4 : ℝ) ^ ∑ i, invalid a b (v i)) (draws p n) =
      (1 + 3 * mean f (outside a b) p) ^ n := by
  induction n with
  | zero => simp [draws, mean]
  | succ n ih =>
    have he (x : ℝ) : (4 : ℝ) ^ invalid a b x = 1 + 3 * outside a b x := by
      unfold outside invalid
      split <;> norm_num
    have hp : mean f (fun x => (4 : ℝ) ^ invalid a b x) p = 1 + 3 * mean f (outside a b) p := by
      simp only [he, mean_add, mean_left, mean_const]
    rw [draws, mean_bind]
    simp only [mean_bind, mean, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add,
      mean_left, mean_right, ih, hp]
    rw [pow_one, mul_comm]

theorem median_probability {p : Program α ℝ} {a b : ℝ} (k : ℕ)
    (h : mean f (outside a b) p ≤ 1 / 16) :
    mean f (outside a b) (medianOf p k) ≤ (1 / 2 : ℝ) ^ k := by
  have hp := mean_nonneg f (outside_nonneg a b) p
  have hb (x : Fin (2 * k + 1) → ℝ) :
      outside a b (median x) * 4 ^ (k + 1) ≤ (4 : ℝ) ^ ∑ i, invalid a b (x i) := by
    by_cases hx : a ≤ median x ∧ median x ≤ b
    · simp only [outside, invalid, ite_eq_left hx, Nat.cast_zero, zero_mul]
      positivity
    · rw [outside, show invalid a b (median x) = 1 from ite_eq_right hx,
        Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ (by norm_num) (median_count x a b hx)
  have hu := mean_mono f hb (draws p (2 * k + 1))
  rw [mean_right, moment_draws] at hu
  rw [medianOf, mean_bind]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 4 ^ (k + 1) by positivity)
  refine hu.trans ?_
  calc
    _ ≤ ((4 : ℝ) / 3) ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
    _ = 4 / 3 * (((4 : ℝ) / 3) ^ 2) ^ k := by rw [pow_succ', pow_mul]
    _ ≤ 4 * ((4 : ℝ) * (1 / 2)) ^ k :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity) (by norm_num)
    _ = _ := by rw [mul_pow, pow_succ]; ring

end

end SFM.Bucket
