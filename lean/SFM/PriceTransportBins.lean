module

public import SFM.PriceTransportPilot
public import SFM.Greedy

/-!
# A finite common phase for all threshold masks

Rescale every clipped coordinate to lie between zero and the number
of bins. One random phase supplies a threshold in each bin. Separation
holds for every phase. For each input coordinate the expected number
of thresholds it crosses is exactly that coordinate. We use the union
of all breakpoint sets so that the phase law is finite and independent
of the unknown function.
-/

@[expose] public section
namespace SFM.PriceTransport.Bins

open Finset Widths SlabSlack
open scoped Classical
noncomputable section

def clip (x : ℝ) := min 1 (max 0 x)

theorem clip_nn (x : ℝ) : 0 ≤ clip x :=
  le_min zero_le_one (le_max_left _ _)

theorem clip_le (x : ℝ) : clip x ≤ 1 := min_le_left _ _

theorem clip_diff (x : ℝ) : clip x = max 0 x - max 0 (x - 1) := by
  unfold clip
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, max_eq_left (by linarith : x - 1 ≤ 0), min_eq_right zero_le_one, sub_zero]
  rw [max_eq_right h]
  rcases le_total x 1 with k | k
  · rw [max_eq_left (by linarith : x - 1 ≤ 0), min_eq_right k, sub_zero]
  · rw [max_eq_right (by linarith : 0 ≤ x - 1), min_eq_left k]
    ring

theorem sum_clip {B : ℕ} {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ B) :
    ∑ j ∈ range B, clip (x - j) = x := by
  let f (j : ℕ) := max 0 (x - j)
  calc
    _ = ∑ j ∈ range B, (f j - f (j+1)) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [f, clip_diff, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
    _ = x := by
      rw [sum_range_sub']
      simp only [f, Nat.cast_zero, sub_zero, max_eq_right hx, max_eq_left (sub_nonpos.mpr hb)]

def phases (R : Finset ℝ) (ha : 0 ∈ R) (hb : 1 ∈ R) : Law ℝ where
  support := R.filter (fun t => 0 < t ∧ t ≤ 1)
  prob := levelGap R
  nonneg _ _ := levelGap_nonneg _ _
  mass := by rw [sum_levelGap ha hb zero_le_one, sub_zero]

variable {R : Finset ℝ} {ha : 0 ∈ R} {hb : 1 ∈ R}

theorem phase_range {t : ℝ} (ht : t ∈ (phases R ha hb).support) : 0 < t ∧ t ≤ 1 :=
  (mem_filter.mp ht).2

theorem covered (ha : 0 ∈ R) (hb : 1 ∈ R) {x : ℝ} (hx : clip x ∈ R) :
    (phases R ha hb).mean (fun t => if t ≤ x then 1 else 0) = clip x := by
  have hcut : (phases R ha hb).support.filter (fun t => t ≤ x) =
      R.filter (fun t => 0 < t ∧ t ≤ clip x) := by
    ext t
    simp only [phases, mem_filter, clip, le_min_iff, le_max_iff]
    constructor
    · rintro ⟨⟨ht,hp,hl⟩,hx⟩
      exact ⟨ht,hp,hl,Or.inr hx⟩
    · rintro ⟨ht,hp,hl,hz⟩
      exact ⟨⟨ht,hp,hl⟩,hz.resolve_left hp.not_ge⟩
  unfold Law.mean
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, hcut]
  exact (sum_levelGap ha hx (clip_nn x)).trans (sub_zero _)

def step (x : ℝ) (j : ℕ) (t : ℝ) : ℝ := if (j : ℝ) + t ≤ x then 1 else 0

theorem count (ha : 0 ∈ R) (hb : 1 ∈ R) {x : ℝ} {B : ℕ} (hx : 0 ≤ x) (hB : x ≤ B)
    (hr : ∀ j < B, clip (x - j) ∈ R) :
    (phases R ha hb).mean (fun t => ∑ j ∈ range B, step x j t) = x := by
  unfold Law.mean
  simp_rw [mul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (sum_clip hx hB)
  refine sum_congr rfl fun j hj => ?_
  simpa only [step, le_sub_iff_add_le', Law.mean] using
    covered ha hb (hr j (mem_range.mp hj))

def mask {T : Type*} (y : T → ℝ) (j : ℕ) (t : ℝ) (i : T) :=
  decide ((j : ℝ) + t ≤ y i)

/-- Every interval of length two inside the scaled range contains a
sampled threshold, even at the endpoint phase one. -/
theorem close {T : Type*} {y : T → ℝ} {B : ℕ} {i k : T} {t : ℝ}
    (ht : 0 < t ∧ t ≤ 1) (hi : 0 ≤ y i) (hk : y k ≤ B)
    (hs : ∀ j < B, mask y j t i = mask y j t k) : y k < y i + 2 := by
  by_contra! h
  let j := ⌊y i⌋₊ + 1
  have hj : (j : ℝ) = (⌊y i⌋₊ : ℝ) + 1 := by simp [j]
  have h₁ := Nat.floor_le hi
  have h₂ := Nat.lt_floor_add_one (y i)
  have hjB : j < B := Nat.cast_lt (α := ℝ) |>.mp (by linarith [ht.1])
  have hi' : ¬ (j : ℝ) + t ≤ y i := by linarith [ht.1]
  have hk' : (j : ℝ) + t ≤ y k := by linarith [ht.2]
  simpa [mask, hi', hk'] using hs j hjB

theorem close_abs {T : Type*} {y : T → ℝ} {B : ℕ} {i k : T} {t : ℝ}
    (ht : 0 < t ∧ t ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ B)
    (hs : ∀ j < B, mask y j t i = mask y j t k) : |y i - y k| < 2 := by
  have h₁ := close ht (hy i).1 (hy k).2 hs
  have h₂ := close ht (hy k).1 (hy i).2 (fun j hj => (hs j hj).symm)
  rw [abs_lt]
  constructor <;> linarith

variable {T J : Type*} [Fintype T] [Fintype J] (y : J → T → ℝ) (B : ℕ)

def breaks :=
  insert (0 : ℝ) (insert 1 (univ.biUnion fun a : J =>
    univ.biUnion fun i : T => (range B).image (fun j : ℕ => clip (y a i - j))))

theorem breakpoint (a : J) (i : T) (j : ℕ) (hj : j < B) :
    clip (y a i - j) ∈ breaks y B :=
  mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
    ⟨a, mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ (mem_range.mpr hj)⟩⟩))

def lottery : Law ℝ :=
  phases (breaks y B) (by simp [breaks]) (by simp [breaks])

theorem lottery_range {t : ℝ} (ht : t ∈ (lottery y B).support) : 0 < t ∧ t ≤ 1 :=
  phase_range ht

theorem lottery_count (a : J) (i : T) (hy : 0 ≤ y a i ∧ y a i ≤ B) :
    (lottery y B).mean (fun t => ∑ j ∈ range B, step (y a i) j t) = y a i :=
  count _ _ hy.1 hy.2 (breakpoint y B a i)

end
end SFM.PriceTransport.Bins
