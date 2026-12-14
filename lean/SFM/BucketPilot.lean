module

public import SFM.BucketCorrection
import Mathlib.Tactic.FieldSimp

/-!
# The absolute pilot after calibration

The sample draws a uniform dyadic scale and a fresh assignment, uses the
two proposal branches, and corrects only the proposed coordinate. The
output encodes a single sign at a fixed common magnitude. The error bound
includes the prices below the last scale and the truncated geometric tail.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SignBase SampleGrid SampleGrid.Program

noncomputable section

variable {α β : Type*}

/-- Scale `j` here is scale `j+1` in the paper. -/
def level (M : ℝ) (j : ℕ) : ℝ := M / 2 ^ j

def buckets (L j : ℕ) : ℕ := 128 * L * 2 ^ (j + 1)

theorem level_pos {M : ℝ} (h : 0 < M) (j : ℕ) : 0 < level M j := by
  unfold level
  positivity

theorem level_zero (M : ℝ) : level M 0 = M := by simp [level]

theorem level_step (M : ℝ) (j : ℕ) : 2 * level M (j + 1) = level M j := by
  rw [level, level, pow_succ]
  field_simp

theorem level_anti {M : ℝ} (h : 0 ≤ M) : Antitone (level M) :=
  fun _ _ he => div_le_div_of_nonneg_left h (by positivity) (pow_le_pow_right₀ (by norm_num) he)

theorem buckets_level (M : ℝ) (L j : ℕ) :
    (buckets L j : ℝ) * level M (j + 1) = 128 * L * M := by
  unfold buckets level
  push_cast
  field_simp

theorem buckets_pos {L : ℕ} (hL : 0 < L) (j : ℕ) : 0 < buckets L j := by
  unfold buckets
  positivity

/-- The half-open choice puts a tie exactly on the lower scale. -/
def inScale (M y : ℝ) (j : ℕ) : Prop :=
  level M (j + 1) < |y| ∧ |y| ≤ level M j

instance (M y : ℝ) (j : ℕ) : Decidable (inScale M y j) := by
  unfold inScale
  infer_instance

theorem has_scale {M y : ℝ} {J : ℕ} (hy : |y| ≤ M) (hj : level M J < |y|) :
    ∃ j < J, inScale M y j := by
  induction J with
  | zero => rw [level_zero] at hj; exact False.elim (hj.not_ge hy)
  | succ n ih =>
    rcases lt_or_ge (level M n) |y| with h | h
    · obtain ⟨j, hj, he⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
    · exact ⟨n, Nat.lt_succ_self _, hj, h⟩

theorem scale_unique {M y : ℝ} {j k : ℕ} (hM : 0 ≤ M)
    (hj : inScale M y j) (hk : inScale M y k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (hj.1.not_ge (hk.2.trans (level_anti hM h)))
  · exact h
  · exact False.elim (hk.1.not_ge (hj.2.trans (level_anti hM h)))

variable [Fintype α] [DecidableEq α] {r : α ↪ ℕ} {f : Finset α → ℝ} {L J : ℕ} {D M : ℝ}

/-- The program is fixed by the measured cap and public parameters only. -/
def sample (r : α ↪ ℕ) (L J : ℕ) (M : ℝ) : Program α (Mark α) :=
  if 0 < M then
    uniform none fun j : Fin J => oneScale r L (buckets L j) J (level M (j + 1)) M
  else .done none

theorem sample_agrees (r : α ↪ ℕ) (f : Finset α → ℝ) (L J : ℕ) (M : ℝ) :
    Every f (agrees (reference r f)) (sample r L J M) := by
  unfold sample
  split
  · exact every_uniform _ _ (by exact True.intro) _ fun _ => oneScale_agrees _ _ _ _ _ _ _
  · exact True.intro

omit [Fintype α] in
/-- Every output has the fixed size or is zero, independently of calibration. -/
theorem mark_size (C : ℝ) (o : Mark α) :
    (∀ i, value C i o = 0) ∨
      ∃ (i : α) (t : Bool), (∀ j, value C j o = if i = j then (if t then C else -C) else 0) := by
  rcases o with _ | ⟨i,t⟩
  · exact .inl fun _ => rfl
  · exact .inr ⟨i, t, fun _ => rfl⟩

def outputMean (r : α ↪ ℕ) (f : Finset α → ℝ) (L J : ℕ) (M : ℝ) (i : α) : ℝ :=
  mean f (value (cap L J M) i) (sample r L J M)

def missRate (r : α ↪ ℕ) (f : Finset α → ℝ) (L : ℕ) (M : ℝ) (i : α) (j : ℕ) : ℝ :=
  failure r f (reference r f) L (buckets L j) (level M (j + 1)) i

theorem Calibrated.missRate_bound (h : Calibrated r f L D M) (i : α) {j : ℕ}
    (hj : inScale M (reference r f i) j) :
    0 ≤ missRate r f L M i j ∧ missRate r f L M i j ≤ 1 / 16 := by
  have : NeZero (buckets L j) := ⟨(buckets_pos h.depth j).ne'⟩
  refine ⟨failure_nonneg _ _ _ _ _ _ _, h.failure_le ?_ (level_pos h.positive _) i hj.1.le⟩
  rw [buckets_level]
  have hL : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr h.depth
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hL) h.positive.le

private theorem mean_level (h : Calibrated r f L D M) (J j : ℕ) (i : α) :
    mean f (value (cap L J M) i)
      (oneScale r L (buckets L j) J (level M (j + 1)) M) =
      if inScale M (reference r f i) j then
        (J : ℝ) * reference r f i * (1 - missRate r f L M i j ^ J)
      else 0 := by
  have : NeZero (buckets L j) := ⟨(buckets_pos h.depth j).ne'⟩
  rw [h.oneScale_law (buckets_level M L j), level_step]
  rfl

theorem Calibrated.mean_on_scale (h : Calibrated r f L D M) (i : α)
    {j : ℕ} (hj : j < J) (hy : inScale M (reference r f i) j) :
    outputMean r f L J M i = reference r f i * (1 - missRate r f L M i j ^ J) := by
  have hJ : 0 < J := (Nat.zero_le j).trans_lt hj
  have : NeZero J := ⟨hJ.ne'⟩
  have hc : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  rw [outputMean, sample, ite_eq_left h.positive, mean_uniform, avg, Fintype.card_fin,
    sum_eq_single_of_mem (⟨j, hj⟩ : Fin J) (mem_univ _)]
  · rw [mean_level h, ite_eq_left hy, mul_assoc, mul_div_cancel_left₀ _ hc.ne']
  · intro k _ hk
    rw [mean_level h, ite_eq_right]
    exact fun hh => hk (Fin.ext (scale_unique h.positive.le hh hy))

theorem Calibrated.mean_omitted (h : Calibrated r f L D M) (hJ : 0 < J) (i : α)
    (hi : |reference r f i| ≤ level M J) :
    outputMean r f L J M i = 0 := by
  have : NeZero J := ⟨hJ.ne'⟩
  rw [outputMean, sample, ite_eq_left h.positive, mean_uniform, avg, sum_eq_zero, zero_div]
  intro k _
  rw [mean_level h, ite_eq_right]
  exact fun hh => hh.1.not_ge (hi.trans (level_anti h.positive.le k.isLt))

theorem Calibrated.coordinate_error (h : Calibrated r f L D M) (hJ : 0 < J) (i : α) :
    |outputMean r f L J M i - reference r f i| ≤ level M J := by
  have hy : |reference r f i| ≤ M :=
    (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ i)).trans h.norm
  rcases le_or_gt |reference r f i| (level M J) with hi | hi
  · rw [h.mean_omitted hJ i hi, zero_sub, abs_neg]
    exact hi
  obtain ⟨j, hj, hscale⟩ := has_scale hy hi
  obtain ⟨hn, hu⟩ := h.missRate_bound i hscale
  rw [h.mean_on_scale i hj hscale,
    show reference r f i * (1 - missRate r f L M i j ^ J) - reference r f i =
      -(reference r f i * missRate r f L M i j ^ J) by ring,
    abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hn J)]
  have hb : missRate r f L M i j ≤ 1 / 2 := hu.trans (by norm_num)
  refine (mul_le_mul hy (pow_le_pow_left₀ hn hb J) (pow_nonneg hn J) h.positive.le).trans_eq ?_
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, level]

theorem Calibrated.bias (h : Calibrated r f L D M) (hJ : 0 < J) :
    (∑ i, |outputMean r f L J M i - reference r f i|) ≤
      (Fintype.card α : ℝ) * M / 2 ^ J := by
  rw [mul_div_assoc, ← card_univ, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ => h.coordinate_error hJ i

/-- The sampling assertion, including the zero-calibration case. The only
numerical promise on the calibration is the lower bound from the paper. -/
theorem absolute_pilot (r : α ↪ ℕ) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hw : ∀ A, f A + f Aᶜ - f univ ≤ D) (hM : budget (reference r f) D ≤ M)
    (hL : 0 < L) (hr : ∀ i, r i < 2 ^ L) (hJ : 0 < J) :
    Every f (agrees (reference r f)) (sample r L J M) ∧
      (∑ i, |outputMean r f L J M i - reference r f i|) ≤
        (Fintype.card α : ℝ) * M / 2 ^ J := by
  refine ⟨sample_agrees _ _ _ _ _, ?_⟩
  have hv : Valid f (reference r f) D :=
    ⟨hf, he, isBase_greedyOn r hf he, hw⟩
  rcases (hv.budget_nonneg.trans hM).eq_or_lt with hz | hp
  · subst M
    have hy := (hv.norm_le hv.base).trans hM
    simpa [outputMean, sample, mean, value] using hy
  · exact (Calibrated.mk hv hM hp hL hr).bias hJ

/-- Integer accuracy exponents, with `L` and `J` specified by the numerical
bounds needed for the error estimate. -/
theorem accuracy (r : α ↪ ℕ) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hw : ∀ A, f A + f Aᶜ - f univ ≤ D) (hM : budget (reference r f) D ≤ M)
    (hL : 0 < L) (hr : ∀ i, r i < 2 ^ L) {n C : ℕ} (hn : 0 < n)
    (hcard : Fintype.card α ≤ n) (hlog : n ≤ 2 ^ L) (hJ : (C + 1) * L ≤ J) :
    (∑ i, |outputMean r f L J M i - reference r f i|) ≤ M / (n : ℝ) ^ C := by
  have hpos := (Nat.mul_pos (Nat.succ_pos C) hL).trans_le hJ
  have hv : Valid f (reference r f) D :=
    ⟨hf, he, isBase_greedyOn r hf he, hw⟩
  refine (absolute_pilot r hf he hw hM hL hr hpos).2.trans ?_
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsize : (Fintype.card α : ℝ) * n ^ C ≤ 2 ^ J := by
    calc
      _ ≤ (n : ℝ) * n ^ C :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = (n : ℝ) ^ (C + 1) := (pow_succ' _ _).symm
      _ ≤ ((2 : ℝ) ^ L) ^ (C + 1) := pow_le_pow_left₀ hn'.le (by exact_mod_cast hlog) _
      _ ≤ _ := by
        rw [← pow_mul, Nat.mul_comm]
        exact pow_le_pow_right₀ (by norm_num) hJ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = M * ((Fintype.card α : ℝ) * n ^ C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize (hv.budget_nonneg.trans hM)

/-- Any public order can be indexed by its consecutive ranks without changing
the reference prices. -/
def tieRank [LinearOrder β] (s : α ↪ β) : α ↪ ℕ :=
  ⟨index s, by
    intro i j e
    rcases lt_trichotomy (s i) (s j) with h | h | h
    · exact False.elim ((index_strict s h).ne e)
    · exact s.injective h
    · exact False.elim ((index_strict s h).ne e.symm)⟩

theorem reference_tieRank [LinearOrder β] (s : α ↪ β) (f : Finset α → ℝ) :
    reference (tieRank s) f = greedyOn s f univ := by
  apply greedy_congr
  intro i j
  exact ⟨fun h => lt_of_not_ge fun h' => h.not_ge (by
    rcases h'.eq_or_lt with e | lt
    · rw [s.injective e]
    · exact (index_strict s lt).le), index_strict s⟩

/-- Version for an arbitrary reference ranking, without a separate indexing
promise. The program is independent of the table once `M` has been chosen. -/
theorem absolute_order [LinearOrder β] (s : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hw : ∀ A, f A + f Aᶜ - f univ ≤ D) (hM : budget (greedyOn s f univ) D ≤ M)
    (hL : 0 < L) (hsize : Fintype.card α ≤ 2 ^ L) (hJ : 0 < J) :
    Every f (agrees (greedyOn s f univ)) (sample (tieRank s) L J M) ∧
      (∑ i, |outputMean (tieRank s) f L J M i - greedyOn s f univ i|) ≤
        (Fintype.card α : ℝ) * M / 2 ^ J := by
  rw [← reference_tieRank] at hM ⊢
  exact absolute_pilot _ hf he hw hM hL (fun i => (index_bound s i).trans_le hsize) hJ

end

end SFM.Bucket
