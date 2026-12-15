module

public import SFM.MeasuredSampleCompiler

/-!
# Compiling clipped ratios from measured affine data

A possibly negative denominator is oriented by its public sign. Clip the
numerator between zero and the resulting nonnegative denominator before
emitting the label. This also handles the zero denominator without a
promise that the provisional row, retry or calibration has succeeded.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels PolicyTrace FiniteMenu.Simulation SampleGrid.Program
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] {h : History α} {u v : Table α → ℝ}

theorem Measured.min (hu : Measured h u) (hv : Measured h v) :
    Measured h (fun f => min (u f) (v f)) := by
  simpa only [min_def] using Measured.branch (hu.le hv) hu hv

private def clipped (x m : ℝ) :=
  max 0 (min |m| (if 0 ≤ m then x else -x))

private theorem clipped_pos (x m : ℝ) (hm : 0 < m) :
    max 0 (min m x) / m = fraction x m := by
  by_cases hx : x ≤ m
  · rw [min_eq_right hx, fraction, min_eq_right ((div_le_one hm).mpr hx)]
    by_cases h : 0 ≤ x
    · rw [max_eq_right h, max_eq_right (div_nonneg h hm.le)]
    · rw [max_eq_left (le_of_not_ge h), zero_div,
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hm.le)]
  · rw [min_eq_left (le_of_not_ge hx), max_eq_right hm.le, div_self hm.ne',
      fraction, min_eq_left ((one_le_div hm).mpr (le_of_not_ge hx)), max_eq_right zero_le_one]

private theorem clipped_prob (x m : ℝ) :
    (if 0 ≤ clipped x m ∧ 0 < |m| ∧ clipped x m ≤ |m|
      then clipped x m / |m| else 0) = fraction x m := by
  by_cases hm : m = 0
  · simp [hm, fraction]
  rw [ite_eq_left ⟨le_max_left _ _, abs_pos.mpr hm, max_le (abs_nonneg _) (min_le_left _ _)⟩]
  rcases lt_or_gt_of_ne hm with hn | hp
  · rw [clipped, ite_eq_right (not_le_of_gt hn), abs_of_neg hn, clipped_pos _ _ (neg_pos.mpr hn)]
    simp only [fraction, neg_div_neg_eq]
  · rw [clipped, ite_eq_left hp.le, abs_of_pos hp, clipped_pos _ _ hp]

/-- The label is selected solely from currently supported signs, including
the identities of the numerator and denominator forms. -/
theorem Measured.coin (hu : Measured h u) (hv : Measured h v) :
    ∃ F : Forms α, ∀ G : Forms α, F ⊆ G → ∀ l : History α, h ⊆ l →
      ∃ a : Menu.Signs ↥G → (FiniteMenu.menu G).Label l, ∀ f,
        ((FiniteMenu.menu G).ratio (a (FiniteMenu.observe G f l)).val).prob f = fraction (u f) (v f) := by
  have hc : Measured h (fun f => clipped (u f) (v f)) :=
    (Measured.zero h).max (hv.abs.min (Measured.branch hv.nonneg hu hu.neg))
  obtain ⟨c, hcp, hc⟩ := hc
  obtain ⟨d, hdp, hd⟩ := hv.abs
  obtain ⟨C, hC⟩ := hcp.finite
  obtain ⟨D, hD⟩ := hdp.finite
  obtain ⟨F, hF⟩ := (hcp.map₂ hdp Prod.mk).decode
  refine ⟨F ∪ (C ∪ D), fun G hG l hl => ?_⟩
  obtain ⟨hF', hCD⟩ := union_subset_iff.mp hG
  obtain ⟨hC', hD'⟩ := union_subset_iff.mp hCD
  obtain ⟨r, hr⟩ := hF G hF' l hl
  refine ⟨fun a => FiniteMenu.coin (hC' (hC (r a))) (hD' (hD (r a)))
    (FiniteMenu.support_mono (hc _).1 (fun _ hq => hl hq))
    (FiniteMenu.support_mono (hd _).1 (fun _ hq => hl hq)), fun f => ?_⟩
  have he := Prod.mk.inj (hr f)
  change (Ratio.mk (c (r (FiniteMenu.observe G f l))) (d (r (FiniteMenu.observe G f l)))).prob f = _
  rw [he.1, he.2]
  simp only [Ratio.prob, (hc f).2, (hd f).2, clipped_prob]

variable [DecidableEq α] {q : ℕ} {D : Decoder α β} {a b : Goal α β}

theorem Compiles.ratio (hu : Measured h u) (hv : Measured h v)
    (ha : Compiles h q D a) (hb : Compiles h q D b) :
    Compiles h q D (fun f g => fraction (u f) (v f) * a f g +
       (1 - fraction (u f) (v f)) * b f g) := by
  obtain ⟨F, hF⟩ := hu.coin hv
  obtain ⟨E, d, hE⟩ := ha
  obtain ⟨A, e, hA⟩ := hb
  refine ⟨F ∪ (E ∪ A), max d e + 1, fun G hG l hl => ?_⟩
  obtain ⟨hF', hEA⟩ := union_subset_iff.mp hG
  obtain ⟨hE', hA'⟩ := union_subset_iff.mp hEA
  obtain ⟨r, hr⟩ := hF G hF' l hl
  obtain ⟨x, sx, hx⟩ := hE.widen hE' le_rfl (le_max_left d e) G (Subset.refl _) l hl
  obtain ⟨y, sy, hy⟩ := hA.widen hA' le_rfl (le_max_right d e) G (Subset.refl _) l hl
  refine ⟨fun z => .signal (r z) (fun t => if t then x z else y z),
    fun z => ?_, fun f hf g => ?_⟩
  · rw [Safe]
    intro t
    cases t
    · exact sy _
    · exact sx _
  · simp only [payoff, mix, hr, Bool.false_eq_true, ↓reduceIte, hx _ hf, hy _ hf]

end
end SFM.MeasuredSample
