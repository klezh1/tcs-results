module

public import SFM.BucketBlocks
public import SFM.BucketMedian

/-!
# Absolute sampling of a reference greedy vector

The table is an arbitrary normalized submodular minor. Neither the maximizing
cut, its value, nor the reference prices are input to the calibration program.
An odd-sample median supplies a measured scale. Sampling uses independent
randomness after the calibration, and the bias estimate applies to every
admissible measured scale separately.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SignBase Competitor SampleGrid SampleGrid.Program

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [LinearOrder β]
variable {f : Finset α → ℝ} {L R J k : ℕ}

/-- The true maximum width, used only in the guarantee. -/
def maxWidth (f : Finset α → ℝ) : ℝ := univ.sup' univ_nonempty (cutWidth f)

theorem width_le (he : f ∅ = 0) (A : Finset α) :
    f A + f Aᶜ - f univ ≤ maxWidth f := by
  have h : cutWidth f A ≤ maxWidth f := le_sup' (cutWidth f) (mem_univ A)
  simpa only [cutWidth, he, sub_zero] using h

theorem maxWidth_attained (f : Finset α → ℝ) : ∃ A, cutWidth f A = maxWidth f := by
  obtain ⟨A, _, h⟩ := exists_mem_eq_sup' univ_nonempty (cutWidth f)
  exact ⟨A, h.symm⟩

/-- The benchmark `M_*` for the specified public order. -/
def benchmark (s : α ↪ β) (f : Finset α → ℝ) : ℝ :=
  budget (greedyOn s f univ) (maxWidth f)

/-- Polynomial factor on a successful calibration. -/
def limit (L : ℕ) (x : ℝ) := 100 * (blockFactor L * x)

/-- Independent repetitions in a genuine odd-sample median. -/
def calibrate (α : Type*) [Fintype α] [DecidableEq α] (L R k : ℕ) : Program α ℝ :=
  medianOf (record α L R) k

theorem calls_calibrate (α : Type*) [Fintype α] [DecidableEq α] (L R k : ℕ) :
    Calls ((2 * k + 1) * (2048 * L ^ 2 + R * 4)) (calibrate α L R k) :=
  calls_medianOf (calls_record _ _ _) _

theorem calibrate_nonneg (f : Finset α → ℝ) (L R k : ℕ) :
    Every f (fun x => 0 ≤ x) (calibrate α L R k) :=
  every_medianOf (record_nonneg f _ _) _

theorem calibration_failure (s : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hL : 0 < L) (hsize : Fintype.card α < 2 ^ L) (hR : 16 ≤ R) (k : ℕ) :
    mean f (outside (benchmark s f) (limit L (benchmark s f))) (calibrate α L R k) ≤
      (1 / 2 : ℝ) ^ k := by
  have hv : Valid f (greedyOn s f univ) (maxWidth f) :=
    ⟨hf, he, isBase_greedyOn s hf he, width_le he⟩
  have hl := hv.record_below (tieRank s) hL hsize hR (maxWidth_attained f)
  have hu := upper_tail (mul_nonneg (blockFactor_nonneg _) hv.budget_nonneg)
    (hv.record_mean (R := R) (tieRank s) hL)
  apply median_probability
  refine (mean_mono f (outside_le _ _) _).trans ?_
  rw [mean_add]
  exact (add_le_add hl hu).trans (by norm_num)

/-- One record followed by a fresh sample at that measured value. -/
def pilot (s : α ↪ β) (L R k J : ℕ) : Program α (ℝ × Mark α) :=
  bind (fun M => bind (fun o => .done (M, o)) (Bucket.sample (tieRank s) L J M))
    (calibrate α L R k)

theorem pilot_calls (s : α ↪ β) (hsize : Fintype.card α ≤ 2 ^ L) (R k J : ℕ) :
    Calls ((2 * k + 1) * (2048 * L ^ 2 + R * 4) + (12 * L + 14 + J * (4 + 4 * L)))
      (pilot s L R k J) :=
  Calls.bind (calls_calibrate _ _ _ _) fun _ =>
    Calls.bind (q' := 0) (sample_calls _ _ _ hsize) fun _ => True.intro

theorem pilot_paths (s : α ↪ β) (f : Finset α → ℝ) (L R k J : ℕ) :
    Every f (fun z => 0 ≤ z.1 ∧ agrees (greedyOn s f univ) z.2) (pilot s L R k J) := by
  rw [← reference_tieRank, pilot]
  exact every_then (calibrate_nonneg _ _ _ _) fun _ hM =>
    every_then (sample_agrees _ _ _ _ _) fun _ ho => ⟨hM, ho⟩

/-- Finite form of the absolute pilot. The bias is conditional on each
possible valid calibration, and the query bound covers every path. -/
theorem absolute (s : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hL : 0 < L) (hsize : Fintype.card α < 2 ^ L) (hR : 16 ≤ R) (k : ℕ) (hJ : 0 < J) :
    Calls ((2 * k + 1) * (2048 * L ^ 2 + R * 4) + (12 * L + 14 + J * (4 + 4 * L)))
      (pilot s L R k J) ∧
    Every f (fun z => 0 ≤ z.1 ∧ agrees (greedyOn s f univ) z.2) (pilot s L R k J) ∧
    mean f (outside (benchmark s f) (limit L (benchmark s f))) (calibrate α L R k) ≤
      (1 / 2 : ℝ) ^ k ∧
    (∀ M, benchmark s f ≤ M →
      (∑ i, |outputMean (tieRank s) f L J M i - greedyOn s f univ i|) ≤
        (Fintype.card α : ℝ) * M / 2 ^ J) :=
  ⟨pilot_calls s hsize.le R k J, pilot_paths _ _ _ _ _ _,
    calibration_failure s hf he hL hsize hR k,
    fun _ hM => (absolute_order s hf he (width_le he) hM hL hsize.le hJ).2⟩

end

end SFM.Bucket
