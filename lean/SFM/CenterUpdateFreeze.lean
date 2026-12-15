module

public import SFM.CenterUpdateBase

/-!
# Freezing distances and choosing representatives

A zero class is selected by its distance row, independently of the
index used to present it. The priority function can place the constant
bits first. Changing a coefficient within one class has a controlled
cost in *both* comparisons of the old and new bases.
-/

@[expose] public section
namespace SFM.CenterUpdate

open Finset Layers Budget EpochCounts
open scoped Classical
noncomputable section

variable {α ι Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

namespace Visit

variable [Fintype α] (v : Visit α Ω) (priority : α → ℕ)

def zeroClass (i : α) := univ.filter fun j => v.raw i j = 0

theorem mem_class {i j : α} : j ∈ v.zeroClass i ↔ v.raw i j = 0 := by
  simp [zeroClass]

theorem self_mem (i : α) : i ∈ v.zeroClass i := v.mem_class.mpr (v.raw_pseudo.self i)

theorem same_class {i j : α} (h : v.raw i j = 0) : v.zeroClass i = v.zeroClass j := by
  ext x
  rw [v.mem_class, v.mem_class]
  have hh : v.raw i x = v.raw j x := by
    linarith only [v.raw_pseudo.triangle i j x, v.raw_pseudo.triangle j i x,
      v.raw_pseudo.symm i j, h]
  rw [hh]

def first (priority : α → ℕ) (A : Finset α) (hA : A.Nonempty) : α :=
  Classical.choose (exists_min_image A priority hA)

/-- Minimum priority in the zero class, with a fixed common tie choice. -/
def rep (i : α) := first priority (v.zeroClass i) ⟨i, v.self_mem i⟩

theorem rep_mem (i : α) : v.rep priority i ∈ v.zeroClass i :=
  (Classical.choose_spec (exists_min_image (v.zeroClass i) priority ⟨i, v.self_mem i⟩)).1

theorem rep_min (i j : α) (h : v.raw i j = 0) :
    priority (v.rep priority i) ≤ priority j :=
  (Classical.choose_spec (exists_min_image (v.zeroClass i) priority ⟨i, v.self_mem i⟩)).2 j
    (v.mem_class.mpr h)

theorem rep_zero (i : α) : v.raw i (v.rep priority i) = 0 := v.mem_class.mp (v.rep_mem priority i)

theorem rep_eq {i j : α} (h : v.raw i j = 0) : v.rep priority i = v.rep priority j := by
  simp only [rep, v.same_class h]

theorem rep_idem (i : α) : v.rep priority (v.rep priority i) = v.rep priority i :=
  (v.rep_eq priority (v.rep_zero priority i)).symm

theorem rep_unique {i : α} (h : ∀ j, v.raw i j = 0 → j = i) : v.rep priority i = i :=
  h _ (v.rep_zero priority i)

theorem rep_priority {i : α}
    (h : ∀ j, v.raw i j = 0 → j ≠ i → priority i < priority j) : v.rep priority i = i := by
  by_contra hn
  exact (h _ (v.rep_zero priority i) hn).not_ge (v.rep_min priority i i (v.raw_pseudo.self i))

theorem rep_pinned {lo hi : α} (h : v.Ends lo hi)
    (hp : ∀ i, i ≠ lo → i ≠ hi → priority lo < priority i ∧ priority hi < priority i) :
    v.rep priority lo = lo ∧ v.rep priority hi = hi := by
  have h₀ : v.raw lo hi ≠ 0 := by
    rw [(h.retained_edges lo).2, h.retained.1]
    norm_num
  constructor
  · apply v.rep_priority priority
    intro j hj hn
    exact (hp j hn (by rintro rfl; exact h₀ hj)).1
  · apply v.rep_priority priority
    intro j hj hn
    exact (hp j (by rintro rfl; exact h₀ ((v.raw_pseudo.symm _ _).trans hj)) hn).2

end Visit

variable (s : Scale)

/-- Numerical form of the coefficient bounds used for comparing the
metrics. The stronger logarithmic estimate is not needed here. -/
structure Coefficients (u : Visit α Ω) where
  a : α → ℝ
  lo : ∀ i, s.p (-16000256) ≤ a i
  hi : ∀ i, a i ≤ s.p (-15872000)
  lip : ∀ i j, |a i - a j| ≤ s.p (-256) * |u.p i - u.p j|

/-- Raw distance and two coefficients may all change. The size of the
additive comparison error retains the factor ρ⁻⁸. -/
theorem offset_compare {a a' : α → ℝ} {d d' : α → α → ℝ} {R : ℝ} {i j : α}
    (hR : 0 ≤ R) (hd : d i j ≤ 2 * d' i j + 2 * R)
    (hn : 0 ≤ d i j) (hb : d i j ≤ 1) (hn' : 0 ≤ d' i j)
    (h₁ : |a i - a' i| ≤ 2 * s.p (-256) * R)
    (h₂ : |a j - a' j| ≤ 2 * s.p (-256) * R)
    (hi : 0 ≤ a' i) (hj : 0 ≤ a' j) (ha : a' i ≤ s.p (-256)) :
    offset s a d i j ≤ 2 * offset s a' d' i j + 10 * s.p (-256) * R := by
  have hψ : discount s (d i j) ≤ 2 * discount s (d' i j) + 2 * s.p (-256) * R := by
    have h := (discount_mono s hd).trans (discount_add s (by positivity) (by positivity))
    linarith only [h, discount_double s hn' (le_refl _), discount_double s hR (le_refl _),
      discount_le (a := R) s]
  have hm : min (a i) (a j) ≤ min (a' i) (a' j) + 2 * s.p (-256) * R := by
    have hh := (abs_min_sub_min_le_max _ _ _ _).trans (max_le h₁ h₂)
    linarith only [(abs_le.mp hh).2]
  have hu : |a i - a j| ≤ |a' i - a' j| + 4 * s.p (-256) * R := by
    rw [abs_sub_comm (a j)] at h₂
    linarith only [h₁, h₂, abs_sub_le (a i) (a' i) (a j), abs_sub_le (a' i) (a' j) (a j)]
  have he := mul_le_mul_of_nonneg_right hm hn
  have hr := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * s.p (-256) * R by
    have := s.nn (-256)
    positivity)
  have hd' := mul_le_mul_of_nonneg_left hd (le_min hi hj)
  have hm' := mul_le_mul_of_nonneg_right ((min_le_left (a' i) (a' j)).trans ha) hR
  unfold offset weight
  linarith only [hψ, hu, he, hr, hd', hm', abs_nonneg (a' i - a' j)]

namespace Coefficients

variable {s : Scale} {u : Visit α Ω} (A : Coefficients s u) (w : Visit α Ω')
  (priority : α → ℕ) (S : Supports α ι)

theorem nn (i : α) : 0 ≤ A.a i := (s.nn _).trans (A.lo i)
theorem small (i : α) : A.a i ≤ s.p (-256) := (A.hi i).trans (s.mono (by decide))

def old := build s A.a A.nn u.d u.d_pseudo u.d_le S

variable [Fintype α]

def frozen := build s (fun i => A.a (w.rep priority i)) (fun i => A.nn (w.rep priority i))
  w.raw w.raw_pseudo w.raw_le S

theorem equal_base {i j : α} (h : w.raw i j = 0) :
    (A.frozen w priority S).base i j = 0 :=
  offset_zero_pair (a := fun l => A.a (w.rep priority l)) (d := w.raw) (i := i) (j := j) s
    (congrArg A.a (w.rep_eq priority h)) h

variable {ξ R : ℝ}

theorem rep_shift (h : u.Fresh w ξ) (hξ : ξ ≤ 1 / 10) (hr : 1 - w.z ≤ R) (i : α) :
    |A.a i - A.a (w.rep priority i)| ≤ 2 * s.p (-256) * R := by
  have hd := u.birth_raw w h hξ hr i (w.rep priority i)
  rw [w.rep_zero, mul_zero, zero_add] at hd
  exact (A.lip _ _).trans ((mul_le_mul_of_nonneg_left ((u.p_gap _ _).trans hd)
    (s.nn _)).trans_eq (by ring))

theorem compare (h : u.Fresh w ξ) (hξ : ξ ≤ 1 / 10) (hr : 1 - w.z ≤ R) (i j : α) :
    (A.old S).base i j ≤ 2 * (A.frozen w priority S).base i j + 10 * s.p (-256) * R ∧
    (A.frozen w priority S).base i j ≤ 2 * (A.old S).base i j + 10 * s.p (-256) * R := by
  have hn := (sub_nonneg.mpr w.zle).trans hr
  have hd : w.raw i j ≤ 2 * u.d i j + 2 * R := by
    linarith only [(u.fresh_range w h hξ i j).2, (abs_sub_le_iff.mp (w.d_close hr i j)).2,
      hn, u.d_pseudo.nonneg i j]
  have hm := A.rep_shift w priority h hξ hr
  constructor
  · exact offset_compare (a := A.a) (a' := fun l => A.a (w.rep priority l)) s hn
      (u.birth_raw w h hξ hr i j) (u.d_pseudo.nonneg i j) (u.d_le i j) (w.raw_nn i j)
      (hm i) (hm j) (A.nn _) (A.nn _) (A.small _)
  · refine offset_compare (a := fun l => A.a (w.rep priority l)) (a' := A.a) s hn
      hd (w.raw_nn i j) (w.raw_le i j) (u.d_pseudo.nonneg i j) ?_ ?_ (A.nn _) (A.nn _) (A.small _)
    · rw [abs_sub_comm]; exact hm i
    · rw [abs_sub_comm]; exact hm j

/-- The frozen base needs no error on unmarked representatives where
the rejection test is quiet, including fixed bits. -/
theorem compare_unmarked {Z : Finset α} {b : ℝ}
    (h : u.Fresh w ξ) (hξ : ξ ≤ 1 / 10) (hr : 1 - w.z ≤ b) (hb : b ≤ 1 / 100)
    (hm : u.Off w Z b) (hu : ∀ i ∉ Z, w.rep priority i = i)
    {i j : α} (hi : i ∉ Z) (hj : j ∉ Z) :
    (A.old S).base i j ≤ 2 * (A.frozen w priority S).base i j ∧
    (A.frozen w priority S).base i j ≤ 2 * (A.old S).base i j := by
  obtain ⟨h₁, h₂⟩ := u.off_gap w Z h hξ hr hb hm hi hj
  have hd : u.d i j ≤ 2 * w.raw i j := by linarith only [h₁, w.raw_nn i j]
  have hd' : w.raw i j ≤ 2 * u.d i j := by linarith only [h₂, u.d_pseudo.nonneg i j]
  change offset s A.a u.d i j ≤ 2 * offset s (fun l => A.a (w.rep priority l)) w.raw i j ∧
    offset s (fun l => A.a (w.rep priority l)) w.raw i j ≤ 2 * offset s A.a u.d i j
  simp only [offset, weight, hu i hi, hu j hj]
  have nn := le_min (A.nn i) (A.nn j)
  constructor
  · linarith only [discount_double s (w.raw_nn i j) hd, mul_le_mul_of_nonneg_left hd nn,
      abs_nonneg (A.a i - A.a j)]
  · linarith only [discount_double s (u.d_pseudo.nonneg i j) hd', mul_le_mul_of_nonneg_left hd' nn,
      abs_nonneg (A.a i - A.a j)]

end Coefficients
end
end SFM.CenterUpdate
