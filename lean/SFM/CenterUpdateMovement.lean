module

public import SFM.CenterUpdateJoint

/-!
# Consequences of the marking and reset rules

All calculations use ordinary joint probabilities of the two orientations.
A watch can therefore test a pair even when it never disagrees under the
retained law. Neither the unmarked comparison nor the watch divides by a
pairwise disagreement probability.
-/

@[expose] public section

namespace SFM.CenterUpdate.Visit

open Finset
open scoped Classical
noncomputable section

variable {α Ω Ω' ι : Type*} [Fintype Ω] [Fintype Ω']
variable (u : Visit α Ω') (v : Visit α Ω) {b R ξ : ℝ} (Z : Finset α)

/-- The ordinary distance check, including both fixed bits. -/
def Fresh (ξ : ℝ) := ∀ i j, |v.d i j - u.d i j| ≤ ξ * u.d i j

/-- The two greedy marking tests, read at a visit where neither applies.
The ordinary test is imposed only on pairs of unfixed labels. -/
structure Off (b : ℝ) : Prop where
  lost_le : ∀ i ∉ Z, ∀ j ∉ Z, v.lost i j ≤ b * u.d i j
  shift_le : ∀ i ∉ Z, ∀ j ∉ Z, u.p i ≠ 0 → u.p i ≠ 1 → u.p j ≠ 0 → u.p j ≠ 1 →
    |(v.p i - u.p i) - (v.p j - u.p j)| ≤ b * u.d i j

/-- The probability threshold did not trigger a new reset. -/
structure Stored (b : ℝ) : Prop where
  sum : ∀ i j, |v.g i j - u.g i j| ≤ b * u.g i j
  orient : ∀ i j o, |v.joint i j o - u.joint i j o| ≤ b * u.g i j

theorem d_close (h : 1 - v.z ≤ R) (i j : α) : |v.d i j - v.raw i j| ≤ R := by
  apply abs_le.mpr
  constructor
  · have hh := mul_le_of_le_one_right (sub_nonneg.mpr v.zle) (v.raw_le i j)
    linarith only [h, v.g_le_d i j, v.mul_gap i j, hh]
  · linarith only [h, v.d_le_g i j, v.g_le_raw i j]

theorem fresh_range (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (i j : α) :
    9 / 10 * u.d i j ≤ v.d i j ∧ v.d i j ≤ 11 / 10 * u.d i j := by
  have hh := abs_sub_le_iff.mp ((h i j).trans
    (mul_le_mul_of_nonneg_right hξ (u.d_pseudo.nonneg i j)))
  constructor <;> linarith only [hh.1, hh.2]

theorem birth_raw (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (hr : 1 - v.z ≤ R) (i j : α) :
    u.d i j ≤ 2 * v.raw i j + 2 * R := by
  linarith only [(u.fresh_range v h hξ i j).1, (abs_sub_le_iff.mp (v.d_close hr i j)).1,
    u.d_pseudo.nonneg i j]

theorem off_gap (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (hR : 1 - v.z ≤ b)
    (hb : b ≤ 1 / 100) (hm : u.Off v Z b) {i j : α} (hi : i ∉ Z) (hj : j ∉ Z) :
    4 / 5 * u.d i j ≤ v.raw i j ∧ v.raw i j ≤ 6 / 5 * u.d i j := by
  have hh := u.fresh_range v h hξ i j
  have hl := (hm.lost_le i hi j hj).trans (mul_le_mul_of_nonneg_right hb (u.d_pseudo.nonneg i j))
  unfold lost at hl
  have hz : 99 / 100 ≤ v.z := by linarith only [hR, hb]
  constructor
  · linarith only [hl, hh.1, v.g_le_raw i j, u.d_pseudo.nonneg i j]
  · linarith only [hh.2, v.g_le_d i j, v.mul_gap i j,
      mul_le_mul_of_nonneg_right hz (v.raw_nn i j), u.d_pseudo.nonneg i j]

/-- Rescaling a signed contrast after conditioning. -/
private theorem change_measure {p q z w t : ℝ} (hz : 1 / 2 ≤ z)
    (h : |z*q - w*p| ≤ t) (h' : |(w-z)*p| ≤ t) :
    |q - p| ≤ 4*t := by
  have he : z * |q - p| ≤ 2*t := by
    rw [← abs_of_pos (show 0 < z by linarith only [hz]), ← abs_mul,
      show z * (q - p) = z*q - w*p + (w-z)*p by ring]
    exact (abs_add_le _ _).trans (by linarith only [h, h'])
  linarith only [he, mul_le_mul_of_nonneg_right hz (abs_nonneg (q - p))]

theorem off_condition (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (hR : 1 - v.z ≤ b)
    (hm : u.Off v Z b) {i j : α} (hi : i ∉ Z) (hj : j ∉ Z) :
    |(v.q i - v.p i) - (v.q j - v.p j)| ≤ 8 * b * u.d i j := by
  have hb := (sub_nonneg.mpr v.zle).trans hR
  have hn := mul_nonneg hb (u.d_pseudo.nonneg i j)
  rw [sub_sub_sub_comm]
  have h₁ : |v.z * (v.q i - v.q j) - 1 * (v.p i - v.p j)| ≤ 2 * (b * u.d i j) := by
    rw [one_mul, abs_sub_comm]
    linarith only [v.rejected_contrast i j, hm.lost_le i hi j hj, hn]
  have h₂ : |(1-v.z)*(v.p i - v.p j)| ≤ 2 * (b * u.d i j) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr v.zle)]
    have hh := mul_le_mul hR ((v.p_gap i j).trans (u.fresh_range v h hξ i j).2)
      (abs_nonneg _) hb
    linarith only [hh, hn]
  exact (change_measure v.mass h₁ h₂).trans_eq (by ring)

theorem off_contrast (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (hR : 1 - v.z ≤ b)
    (hm : u.Off v Z b) {i j : α} (hi : i ∉ Z) (hj : j ∉ Z)
    (hi₀ : u.p i ≠ 0) (hi₁ : u.p i ≠ 1) (hj₀ : u.p j ≠ 0) (hj₁ : u.p j ≠ 1) :
    |(v.q i - u.p i) - (v.q j - u.p j)| ≤ 9 * b * u.d i j := by
  have h₁ := abs_le.mp (u.off_condition v Z h hξ hR hm hi hj)
  have h₂ := abs_le.mp (hm.shift_le i hi j hj hi₀ hi₁ hj₀ hj₁)
  exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.1], by linarith only [h₁.2, h₂.2]⟩

theorem contrast_reset {G : Geometry α ι} (hg : G.raw = v.raw)
    (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (hr : 1 - v.z ≤ R)
    (hR : R ≤ b) (hb : b ≤ 1 / 100) (hm : u.Off v Z b) :
    (v.snapshot u Z hr).Contrast G b := by
  intro i hi j hj hi' hj'
  have h₁ := u.off_contrast v Z h hξ (hr.trans hR) hm hi hj hi'.1 hi'.2 hj'.1 hj'.2
  have h₂ := (u.off_gap v Z h hξ (hr.trans hR) hb hm hi hj).1
  have hb' := ((sub_nonneg.mpr v.zle).trans hr).trans hR
  rw [hg]
  refine h₁.trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ hb', mul_nonneg hb' (u.d_pseudo.nonneg i j)]

theorem endpoints {lo hi : α} (hu : u.Ends lo hi) (hv : v.Ends lo hi)
    (hl : lo ∉ Z) (hh : hi ∉ Z) (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10)
    (hr : 1 - v.z ≤ R) (hR : R ≤ b) (hm : u.Off v Z b)
    {ε : ℝ} (hε : 32 * ξ ≤ ε) (hb : 256 * b ≤ ε) :
    (v.snapshot u Z hr).Endpoints ε := by
  have h₁ (i : α) : |v.p i - u.p i| ≤ ξ * min (u.p i) (1 - u.p i) := by
    rcases min_choice (u.p i) (1-u.p i) with he | he <;> rw [he]
    · simpa only [(hv.ordinary_edges i).1, (hu.ordinary_edges i).1] using h i lo
    · simpa only [(hv.ordinary_edges i).2, (hu.ordinary_edges i).2,
        sub_sub_sub_cancel_left, abs_sub_comm (u.p i) (v.p i)] using h i hi
  have h₂ (i : α) (hi' : i ∉ Z) :
      |v.q i - v.p i| ≤ 8 * b * min (u.p i) (1 - u.p i) := by
    rcases min_choice (u.p i) (1-u.p i) with he | he <;> rw [he]
    · simpa only [hv.retained.1, hv.ordinary.1, sub_self, sub_zero, (hu.ordinary_edges i).1]
        using u.off_condition v Z h hξ (hr.trans hR) hm hi' hl
    · simpa only [hv.retained.2, hv.ordinary.2, sub_self, sub_zero, (hu.ordinary_edges i).2]
        using u.off_condition v Z h hξ (hr.trans hR) hm hi' hh
  have hn (i : α) := le_min (u.p_range i).1 (sub_nonneg.mpr (u.p_range i).2)
  constructor
  · intro i
    change |v.p i - u.p i| ≤ ε / 2 * (min (u.p i) (1 - u.p i) / 16)
    linarith only [h₁ i, mul_le_mul_of_nonneg_right hε (hn i)]
  · intro i hi'
    change |v.q i - v.p i| ≤ ε / 2 * (min (u.p i) (1 - u.p i) / 16)
    linarith only [h₂ i hi', mul_le_mul_of_nonneg_right hb (hn i)]

/-- Both the old and the new denominator are close to one. -/
theorem z_change (hu : 1 - u.z ≤ b) (hv : 1 - v.z ≤ b) : |u.z - v.z| ≤ b :=
  abs_sub_le_iff.mpr ⟨by linarith only [hv, u.zle], by linarith only [hu, v.zle]⟩

theorem stored_raw (hu : 1 - u.z ≤ b) (hv : 1 - v.z ≤ b)
    (h : u.Stored v b) (i j : α) :
    |v.raw i j - u.raw i j| ≤ 4 * b * u.raw i j := by
  have hb := (sub_nonneg.mpr u.zle).trans hu
  have h₁ : |v.z * v.raw i j - u.z * u.raw i j| ≤ b * u.raw i j := by
    rw [v.mul_gap, u.mul_gap]
    exact (h.sum i j).trans (mul_le_mul_of_nonneg_left (u.g_le_raw i j) hb)
  have h₂ : |(u.z - v.z) * u.raw i j| ≤ b * u.raw i j := by
    rw [abs_mul, abs_of_nonneg (u.raw_nn i j)]
    exact mul_le_mul_of_nonneg_right (u.z_change v hu hv) (u.raw_nn i j)
  exact (change_measure v.mass h₁ h₂).trans_eq (by ring)

theorem stored_contrast (hu : 1 - u.z ≤ b) (hv : 1 - v.z ≤ b)
    (h : u.Stored v b) (i j : α) :
    |(v.q i - v.q j) - (u.q i - u.q j)| ≤ 8 * b * u.raw i j := by
  have hb := (sub_nonneg.mpr u.zle).trans hu
  have hn := mul_nonneg hb (u.raw_nn i j)
  have h₁ : |v.z * (v.q i - v.q j) - u.z * (u.q i - u.q j)| ≤ 2 * (b * u.raw i j) := by
    rw [v.joint_diff, u.joint_diff, sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    linarith only [h.orient i j true, h.orient i j false, mul_le_mul_of_nonneg_left
      (u.g_le_raw i j) hb]
  have h₂ : |(u.z - v.z) * (u.q i - u.q j)| ≤ 2 * (b * u.raw i j) := by
    rw [abs_mul]
    exact (mul_le_mul (u.z_change v hu hv) (u.q_gap i j) (abs_nonneg _) hb).trans
      (by linarith only [hn])
  exact (change_measure v.mass h₁ h₂).trans_eq (by ring)

theorem stored_edges {lo hi : α} (hu : u.Ends lo hi) (hv : v.Ends lo hi)
    (hu' : 1 - u.z ≤ b) (hv' : 1 - v.z ≤ b)
    (h : u.Stored v b) (i : α) : |v.q i - u.q i| ≤ 8 * b * min (u.q i) (1-u.q i) := by
  rcases min_choice (u.q i) (1-u.q i) with he | he <;> rw [he]
  · simpa only [hv.retained.1, hu.retained.1, sub_zero, (hu.retained_edges i).1]
      using u.stored_contrast v hu' hv' h i lo
  · simpa only [hv.retained.2, hu.retained.2, sub_sub_sub_cancel_right, (hu.retained_edges i).2]
      using u.stored_contrast v hu' hv' h i hi

theorem stored_range (hu : 1 - u.z ≤ b) (hv : 1 - v.z ≤ b)
    (hb : b ≤ 1 / 100) (h : u.Stored v b) (i j : α) :
    u.raw i j / 2 ≤ v.raw i j ∧ v.raw i j ≤ 2 * u.raw i j := by
  have hh := abs_sub_le_iff.mp (u.stored_raw v hu hv h i j)
  have hl := mul_le_mul_of_nonneg_right hb (u.raw_nn i j)
  constructor <;> linarith only [hh.1, hh.2, hl, u.raw_nn i j]

theorem stored_zero (hu : 1 - u.z ≤ b) (hv : 1 - v.z ≤ b)
    (hb : b ≤ 1 / 100) (h : u.Stored v b) (i j : α) :
    v.raw i j = 0 ↔ u.raw i j = 0 := by
  obtain ⟨h₁, h₂⟩ := u.stored_range v hu hv hb h i j
  constructor
  · intro h₀
    linarith only [h₁, h₀, u.raw_nn i j]
  · intro h₀
    linarith only [h₂, h₀, v.raw_nn i j]

end
end SFM.CenterUpdate.Visit
