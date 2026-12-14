module

public import SFM.BucketTrials
public import SFM.Competitor

/-!
# One calibration block for the absolute pilot

The record combines the maximum of all dyadic bucket trials with an
independent maximum of sixteen width measurements. The latter needs
only constant confidence because the entire block will be repeated.
We include every public dyadic scale below `2^L`, even if the minor has
fewer labels. These extra trials obey the same upper expectation bound.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SampleGrid SampleGrid.Program Competitor Interleave

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {L R : ℕ}
variable {f : Finset α → ℝ} {y : α → ℝ} {D : ℝ}

def widthDraw (α : Type*) [Fintype α] [DecidableEq α] : Program α ℝ :=
  uniform 0 fun A : Finset α => readMass ∅ A Aᶜ fun w => .done (4 * w)

def widthRecord (α : Type*) [Fintype α] [DecidableEq α] (R : ℕ) : Program α ℝ :=
  peak (fun _ => widthDraw α) R

def bucketRecord (α : Type*) [Fintype α] [DecidableEq α] (L : ℕ) : Program α ℝ :=
  peak (fun j => peak (fun _ => trial α (128 * L * 2 ^ j)) (1024 * L)) L

def record (α : Type*) [Fintype α] [DecidableEq α] (L R : ℕ) : Program α ℝ :=
  bind (fun B => bind (fun w => .done (B + (64 * (L : ℝ) + 2) * w)) (widthRecord α R))
    (bucketRecord α L)

def blockFactor (L : ℕ) : ℝ := 1024 * (L : ℝ) ^ 2 + 4 * (64 * (L : ℝ) + 2)

theorem blockFactor_nonneg (L : ℕ) : 0 ≤ blockFactor L := by unfold blockFactor; positivity

theorem calls_widthDraw (α : Type*) [Fintype α] [DecidableEq α] : Calls 4 (widthDraw α) := by
  apply Calls.uniform
  intro A
  simp [readMass, Calls]

theorem calls_record (α : Type*) [Fintype α] [DecidableEq α] (L R : ℕ) :
    Calls (2048 * L ^ 2 + R * 4) (record α L R) := by
  have hb : Calls (L * (1024 * L * 2)) (bucketRecord α L) :=
    calls_peak L fun _ _ => calls_peak _ fun _ _ => calls_trial _ _
  have hw : Calls (R * 4) (widthRecord α R) := calls_peak _ fun _ _ => calls_widthDraw α
  rw [show 2048 * L ^ 2 = L * (1024 * L * 2) by ring]
  exact Calls.bind hb fun _ => Calls.bind (q' := 0) hw fun _ => True.intro

theorem record_nonneg (f : Finset α → ℝ) (L R : ℕ) :
    Every f (fun x => 0 ≤ x) (record α L R) := by
  unfold record bucketRecord widthRecord
  refine every_then (every_peak _ _ _) fun B hb => every_then (every_peak _ _ _) fun w hw => ?_
  rw [Every]
  positivity

theorem widthDraw_law (f : Finset α → ℝ) (g : ℝ → ℝ) :
    mean f g (widthDraw α) = avg fun A => g (4 * cutWidth f A) := by
  simp only [widthDraw, mean_uniform, mean_readMass, mean, mass, empty_union,
    union_compl, cutWidth]

/-- The width trial reaches the true maximum with probability at least a third.
The counting result uses the symmetric submodular cut function. -/
theorem widthDraw_below (hf : IsSubmodular f) (Y : Finset α)
    (hmax : ∀ A, cutWidth f A ≤ cutWidth f Y) :
    mean f (below (cutWidth f Y)) (widthDraw α) ≤ 2 / 3 := by
  have ht := mean_below_complement f (cutWidth f Y) (widthDraw α)
  have hp : (1 : ℝ) / 3 ≤ mean f
      (fun x => if cutWidth f Y ≤ x then 1 else 0) (widthDraw α) := by
    have hc : 0 < (Fintype.card (Finset α) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [widthDraw_law, avg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ hc]
    have hs := Nat.cast_le (α := ℝ) |>.mpr (width_pilot_count hf Y hmax)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hs
    linarith only [hs]
  linarith only [ht, hp]

theorem widthRecord_below (hR : 16 ≤ R) (hf : IsSubmodular f) (Y : Finset α)
    (hmax : ∀ A, cutWidth f A ≤ cutWidth f Y) :
    mean f (below (cutWidth f Y)) (widthRecord α R) ≤ 1 / 100 := by
  refine (below_repeat f (widthDraw α) R _).trans ?_
  refine (pow_le_pow_of_le_one (mean_below_range _ _ _).1 (mean_below_range _ _ _).2 hR).trans ?_
  exact (pow_le_pow_left₀ (mean_below_range f _ _).1 (widthDraw_below hf Y hmax) _).trans
    (by norm_num)

theorem Valid.widthRecord_le (h : Valid f y D) :
    Every f (fun z => z ≤ 4 * D) (widthRecord α R) := by
  have hd : 0 ≤ 4 * D := mul_nonneg (by norm_num) h.width_nonneg
  have hs : Every f (fun z => z ≤ 4 * D) (widthDraw α) := by
    apply every_uniform f (fun z => z ≤ 4 * D) hd
    intro A
    change 4 * mass f ∅ A Aᶜ ≤ 4 * D
    rw [cut_mass h.normalized]
    exact mul_le_mul_of_nonneg_left (h.width A) (by norm_num)
  suffices ∀ n, Every f (fun z => z ≤ 4 * D) (peak (fun _ => widthDraw α) n) from this R
  intro n
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [peak]
    exact every_then ih fun _ hx => every_then hs fun _ hy => max_le hx hy

theorem Valid.bucketRecord_mean (h : Valid f y D) (r : α ↪ ℕ) (hL : 0 < L) :
    mean f positivePart (bucketRecord α L) ≤ 1024 * (L : ℝ) ^ 2 * budget y D := by
  have hm (m : ℕ) [NeZero m] : mean f positivePart (trial α m) ≤ budget y D := by
    have he : mean f positivePart (trial α m) = mean f id (trial α m) := by
      rw [mean_trial r, mean_trial r]
      have hh (x : ℝ) : positivePart (m * |x|) = m * |x| :=
        max_eq_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      simp only [hh, id_eq]
    exact he.trans_le (h.trial_mean r)
  unfold bucketRecord
  refine le_trans (mean_peak (a := ((1024 * L : ℕ) : ℝ) * budget y D) _ ?_) ?_
  · intro j _
    have : NeZero (128 * L * 2 ^ j) := ⟨by positivity⟩
    exact mean_peak _ fun _ _ => hm _
  · push_cast
    exact le_of_eq (by ring)

theorem Valid.record_mean (h : Valid f y D) (r : α ↪ ℕ) (hL : 0 < L) :
    mean f positivePart (record α L R) ≤ blockFactor L * budget y D := by
  let c := 64 * (L : ℝ) + 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : D ≤ budget y D := by
    unfold budget
    linarith only [h.width_nonneg, show 0 ≤ ∑ i, |y i| from sum_nonneg fun _ _ => abs_nonneg _]
  have hwd : 0 ≤ c * (4 * D) := mul_nonneg hc (mul_nonneg (by norm_num) h.width_nonneg)
  rw [record, mean_bind]
  calc
    _ ≤ mean f (fun B => positivePart B + c * (4 * D)) (bucketRecord α L) := by
      apply mean_mono
      intro B
      rw [mean_bind]
      refine (mean_on_every h.widthRecord_le (h := fun _ => positivePart B + c * (4 * D))
        ?_).trans_eq (mean_const f _ _)
      intro w hw
      rw [mean, positivePart, positivePart]
      exact max_le (add_nonneg (le_max_left _ _) hwd)
        (add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left hw hc))
    _ ≤ _ := by
      rw [mean_add, mean_const, blockFactor]
      have hx := mul_le_mul_of_nonneg_left hd hc
      unfold c at hx ⊢
      linarith only [hx, h.bucketRecord_mean r hL]

theorem Valid.bucketRecord_below (h : Valid f y D) (r : α ↪ ℕ) (hL : 0 < L)
    (hsize : Fintype.card α < 2 ^ L) (hsmall : 64 * L * D < ∑ i, |y i|) :
    mean f (below (budget y D)) (bucketRecord α L) ≤ 1 / 100 := by
  have hy : 0 < ∑ i, |y i| :=
    (mul_nonneg (by positivity) h.width_nonneg).trans_lt hsmall
  obtain ⟨j, hj, hprob⟩ := h.some_trial r hy hL hsize hsmall.le
  let p := trial α (128 * L * 2 ^ j)
  let a := 64 * ∑ i, |y i|
  have ha : budget y D ≤ a := by
    have hd : D ≤ L * D := le_mul_of_one_le_left h.width_nonneg (Nat.one_le_cast.mpr hL)
    unfold budget a
    linarith only [hd, hsmall, h.width_nonneg]
  refine (mean_mono f (below_mono ha) _).trans ?_
  unfold bucketRecord
  refine (below_peak_le _ _ hj _).trans ((below_repeat f p _ a).trans ?_)
  exact decay hL (mean_below_range f a p).1
    ((add_le_add le_rfl hprob).trans_eq (mean_below_complement f a p))

/-- In the large-width case use the width pilot. In the other case a large
bucket alone pays the required lower bound. -/
theorem Valid.record_below (h : Valid f y D) (r : α ↪ ℕ) (hL : 0 < L)
    (hsize : Fintype.card α < 2 ^ L) (hR : 16 ≤ R) (hatt : ∃ Y, cutWidth f Y = D) :
    mean f (below (budget y D)) (record α L R) ≤ 1 / 100 := by
  let c := 64 * (L : ℝ) + 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : Every f (fun B => 0 ≤ B) (bucketRecord α L) := every_peak _ _ _
  have hw : Every f (fun w => 0 ≤ w) (widthRecord α R) := every_peak _ _ _
  rw [record, mean_bind]
  rcases lt_or_ge (64 * L * D) (∑ i, |y i|) with hsmall | hlarge
  · refine (mean_mono f (h := below (budget y D)) ?_ _).trans
      (h.bucketRecord_below r hL hsize hsmall)
    intro B
    rw [mean_bind]
    refine (mean_on_every hw (h := fun _ => below (budget y D) B) ?_).trans_eq (mean_const _ _ _)
    intro w hw'
    rw [mean]
    have hle : B ≤ B + c * w := le_add_of_nonneg_right (mul_nonneg hc hw')
    by_cases ha : budget y D ≤ B
    · simp [below, ha, ha.trans hle, c]
    · exact (below_range _ _).2.trans_eq (ite_eq_right ha).symm
  · obtain ⟨Y, hY⟩ := hatt
    have hmax (A) : cutWidth f A ≤ cutWidth f Y := by
      rw [hY, cutWidth, h.normalized, sub_zero]
      exact h.width _
    have hwd := widthRecord_below hR h.submod Y hmax
    rw [hY] at hwd
    refine (mean_on_every hb (h := fun _ => (1 : ℝ) / 100) ?_).trans_eq (mean_const _ _ _)
    intro B hB
    rw [mean_bind]
    refine (mean_mono f (h := below D) ?_ _).trans hwd
    intro w
    rw [mean]
    by_cases ha : D ≤ w
    · have hu : budget y D ≤ B + c * w := by
        have hm := mul_le_mul_of_nonneg_left ha hc
        unfold budget c at hm ⊢
        linarith only [hB, hlarge, hm]
      simp [below, ha, hu, c]
    · exact (below_range _ _).2.trans_eq (ite_eq_right ha).symm

end

end SFM.Bucket
