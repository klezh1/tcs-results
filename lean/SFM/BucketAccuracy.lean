module

public import SFM.BucketAbsolute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absolute pilot at the paper's accuracy parameters

The same real accuracy exponent controls both the probability of an invalid
record and the conditional bias at each valid calibration. The numerical
bounds include every table read used to obtain the record and one sample.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SignBase SampleGrid.Program

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [LinearOrder β]
variable {n L J k R : ℕ} {C : ℝ} {f : Finset α → ℝ}

private theorem power_bound (h : n ≤ 2 ^ L) (hC : 0 ≤ C) (hk : (L : ℝ) * C ≤ k) :
    (n : ℝ) ^ C ≤ (2 : ℝ) ^ k := by
  have hn : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast h
  calc
    _ ≤ ((2 : ℝ) ^ L) ^ C := Real.rpow_le_rpow (Nat.cast_nonneg n) hn hC
    _ = (2 : ℝ) ^ ((L : ℝ) * C) := (Real.rpow_natCast_mul (by norm_num) L C).symm
    _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
    _ = _ := Real.rpow_natCast _ _

theorem calibration_accuracy (s : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hn : 0 < n) (hN : Fintype.card α ≤ n) (hsize : n < 2 ^ L) (hL : 0 < L)
    (hR : 16 ≤ R) (hC : 0 < C) (hk : (L : ℝ) * C ≤ k) :
    mean f (outside (benchmark s f) (limit L (benchmark s f))) (calibrate α L R k) ≤
      (n : ℝ) ^ (-C) := by
  refine (calibration_failure s hf he hL (hN.trans_lt hsize) hR k).trans ?_
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn'.le, one_div, inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn' C)
    (power_bound hsize.le hC.le hk)

theorem sampling_accuracy (s : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hn : 0 < n) (hN : Fintype.card α ≤ n) (hsize : n < 2 ^ L) (hL : 0 < L)
    (hC : 0 < C) (hJ : (L : ℝ) * (C + 1) ≤ J) {M : ℝ} (hM : benchmark s f ≤ M) :
    (∑ i, |outputMean (tieRank s) f L J M i - greedyOn s f univ i|) ≤ (n : ℝ) ^ (-C) * M := by
  have hJ' : 0 < J := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hJ)
  have hv : Valid f (greedyOn s f univ) (maxWidth f) :=
    ⟨hf, he, isBase_greedyOn s hf he, width_le he⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : (Fintype.card α : ℝ) * (n : ℝ) ^ C ≤ 2 ^ J := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (Real.rpow_nonneg hn'.le C)).trans ?_
    rw [mul_comm, ← Real.rpow_add_one hn'.ne']
    exact power_bound hsize.le (by positivity) hJ
  refine (absolute_order s hf he (width_le he) hM hL (hN.trans hsize.le) hJ').2.trans ?_
  rw [Real.rpow_neg hn'.le, inv_mul_eq_div, div_le_div_iff₀ (by positivity)
    (Real.rpow_pos_of_pos hn' C)]
  rw [mul_comm _ M, mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow (hv.budget_nonneg.trans hM)

/-- On every path a decoded sample is zero or carries the common magnitude
at one coordinate, with that coordinate's true sign. -/
def signedOutput (y : α → ℝ) (L J : ℕ) (z : ℝ × Mark α) : Prop :=
  0 ≤ z.1 ∧
    ((∀ j, value (cap L J z.1) j z.2 = 0) ∨
      ∃ i, y i ≠ 0 ∧ ∀ j, value (cap L J z.1) j z.2 =
        if i = j then (if 0 < y i then cap L J z.1 else -cap L J z.1) else 0)

theorem signed_paths (s : α ↪ β) (f : Finset α → ℝ) (L R k J : ℕ) :
    Every f (signedOutput (greedyOn s f univ) L J) (pilot s L R k J) := by
  refine every_transfer (pilot_paths s f L R k J) ?_
  rintro ⟨M, _ | ⟨i,t⟩⟩ h
  · exact ⟨h.1, .inl fun _ => rfl⟩
  · have ht : t = decide (0 < greedyOn s f univ i) := h.2.2
    refine ⟨h.1, .inr ⟨i, h.2.1, fun j => ?_⟩⟩
    simp [value, ht]

/-- The absolute pilot with `L = ceil(log₂(2n))`, a median of `2k+1` blocks
and `J` dyadic scales. The program measures its own calibration record. -/
theorem pilot_absolute (s : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hn : 0 < n) (hN : Fintype.card α ≤ n) (hC : 0 < C) :
    let L := Nat.clog 2 (2 * n)
    let k := ⌈(L : ℝ) * C⌉₊
    let J := ⌈(C + 5) * (L : ℝ)⌉₊
    Calls ((2 * k + 1) * (2048 * L ^ 2 + 64) + (12 * L + 14 + J * (4 + 4 * L)))
      (pilot s L 16 k J) ∧
    Every f (signedOutput (greedyOn s f univ) L J) (pilot s L 16 k J) ∧
    mean f (outside (benchmark s f) (limit L (benchmark s f))) (calibrate α L 16 k) ≤
      (n : ℝ) ^ (-C) ∧
    ∀ M, benchmark s f ≤ M →
      (∑ i, |outputMean (tieRank s) f L J M i - greedyOn s f univ i|) ≤ (n : ℝ) ^ (-C) * M := by
  intro L k J
  have hl : 0 < L := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < 2 * n)
  have hs : n < 2 ^ L :=
    (show n < 2 * n by omega).trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hj : (L : ℝ) * (C + 1) ≤ J := by
    refine le_trans ?_ (Nat.le_ceil ((C + 5) * (L : ℝ)))
    linarith only [Nat.cast_nonneg (α := ℝ) L]
  exact ⟨pilot_calls s (hN.trans hs.le) 16 k J, signed_paths _ _ _ _ _ _,
    calibration_accuracy s hf he hn hN hs hl le_rfl hC (Nat.le_ceil _),
    fun _ hm => sampling_accuracy s hf he hn hN hs hl hC hj hm⟩

end

end SFM.Bucket
