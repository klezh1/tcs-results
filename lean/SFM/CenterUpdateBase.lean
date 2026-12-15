module

public import SFM.CenterUpdateAge
public import SFM.SparseScales

/-!
# The birth and frozen bases

The discount is increasing and subadditive on nonnegative arguments.
These properties and the diameter bound on disagreement prove directly
that the full base is a pseudometric, without assuming independent bits.
The integer scale grid is the one in Budget.
-/

@[expose] public section
namespace SFM.CenterUpdate

open Finset Layers Budget EpochCounts
open scoped Classical
noncomputable section

variable {α ι : Type*} (s : Scale)

theorem discount_zero : discount s 0 = 0 := by simp [discount, s.nn]

theorem discount_mono {a b : ℝ} (h : a ≤ b) : discount s a ≤ discount s b :=
  min_le_min (mul_le_mul_of_nonneg_left h (s.nn _))
    (min_le_min (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (s.nn _))
      (add_le_add_right (mul_le_mul_of_nonneg_left h (s.nn _)) _))

theorem discount_nn {a : ℝ} (h : 0 ≤ a) : 0 ≤ discount s a :=
  (discount_zero s).ge.trans (discount_mono s h)

theorem discount_le {a : ℝ} : discount s a ≤ s.p (-256) * a := min_le_left _ _

/-- Dividing the discount by the argument gives a decreasing function.
The multiplication form avoids exceptional cases at zero. -/
theorem discount_slope {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * discount s y ≤ y * discount s x := by
  have hy := hx.trans hxy
  have hroot : x * Real.sqrt y ≤ y * Real.sqrt x := by
    calc
      _ = Real.sqrt x * (Real.sqrt x * Real.sqrt y) := by rw [← mul_assoc, Real.mul_self_sqrt hx]
      _ ≤ Real.sqrt y * (Real.sqrt x * Real.sqrt y) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (by positivity)
      _ = _ := by rw [mul_left_comm, Real.mul_self_sqrt hy, mul_comm]
  have hl := mul_le_mul_of_nonneg_left (discount_le (a := y) s) hx
  have hm := mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _) :
      discount s y ≤ s.p (-16000256) * Real.sqrt y) hx
  have hr := mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_right _ _) :
      discount s y ≤ s.p (-32000320) + s.p (-800000) * y) hx
  unfold discount at *
  rcases min_choice (s.p (-256) * x)
      (min (s.p (-16000256) * Real.sqrt x) (s.p (-32000320) + s.p (-800000) * x))
      with h | h <;> rw [h]
  · linarith only [hl]
  rcases min_choice (s.p (-16000256) * Real.sqrt x)
      (s.p (-32000320) + s.p (-800000) * x) with h' | h' <;> rw [h']
  · linarith only [hm, mul_le_mul_of_nonneg_left hroot (s.nn (-16000256))]
  · linarith only [hr, mul_le_mul_of_nonneg_left hxy (s.nn (-32000320))]

theorem discount_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    discount s (x+y) ≤ discount s x + discount s y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · rw [← h, discount_zero]
    exact add_nonneg (discount_nn _ hx) (discount_nn _ hy)
  apply le_of_mul_le_mul_left _ h
  linarith only [discount_slope s hx (le_add_of_nonneg_right hy : x ≤ x+y),
    discount_slope s hy (le_add_of_nonneg_left hx : y ≤ x+y)]

theorem discount_double {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ 2 * y) :
    discount s x ≤ 2 * discount s y := by
  rw [two_mul] at h ⊢
  exact (discount_mono s h).trans (discount_add s hy hy)

/-- Up to the short-pair cutoff, the linear slope is at least 1/k²⁵. -/
theorem discount_short {d : ℝ} (hd : 0 ≤ d) (h : d ≤ s.p (-30432000)) :
    s.p (-800000) * d ≤ discount s d := by
  refine le_min (mul_le_mul_of_nonneg_right (s.mono (by decide)) hd) (le_min ?_
    (le_add_of_nonneg_left (s.nn _)))
  have hr : Real.sqrt d ≤ s.p (-15216000) := by
    rw [Real.sqrt_le_iff]
    exact ⟨s.nn _, by rw [sq, s.mul]; exact h⟩
  have hh : s.p (-800000) * Real.sqrt d ≤ s.p (-16000256) :=
    s.combine hr (by decide)
  rw [← Real.mul_self_sqrt hd, Real.sqrt_mul_self (Real.sqrt_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)

theorem discount_long {d : ℝ} (h : s.p (-30432000) ≤ d) :
    s.p (-31232000) ≤ discount s d := by
  have ht := (discount_short s (s.nn _) le_rfl).trans (discount_mono s h)
  rw [s.mul] at ht
  exact ht

/-- Invert the discount on a prescribed short angular pair. -/
theorem discount_invert {d : ℝ} (h : discount s d < s.p (-31968000)) :
    d ≤ s.p (-31168000) := by
  by_contra! hn
  have hh := (discount_short s (s.nn _) (s.mono (show (-31168000 : ℤ) ≤ -30432000 by decide))).trans
    (discount_mono s hn.le)
  rw [s.mul] at hh
  exact h.not_ge hh

/-- Scalar coefficient part of the base. -/
def weight (a b d : ℝ) := |a - b| + min a b * d

theorem weight_triangle {x y z a b c : ℝ} (hxy : x ≤ y + z)
    (hx : x ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    weight a c x ≤ weight a b y + weight b c z := by
  unfold weight
  rcases le_total (min a c) b with h | h
  · have h₁ := mul_le_mul_of_nonneg_left hxy (le_min ha hc)
    have h₂ := mul_le_mul_of_nonneg_right (le_min (min_le_left _ _) h) hy
    have h₃ := mul_le_mul_of_nonneg_right (le_min h (min_le_right _ _)) hz
    linarith only [h₁, h₂, h₃, abs_sub_le a b c]
  · have h₁ := mul_le_mul_of_nonneg_left hxy hb
    have h₂ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h)
    obtain ⟨h₃, h₄⟩ := le_min_iff.mp h
    rw [min_eq_right h₃, min_eq_left h₄, abs_of_nonneg (sub_nonneg.mpr h₃),
      abs_of_nonpos (sub_nonpos.mpr h₄)]
    rcases le_total a c with h' | h'
    · rw [min_eq_left h', abs_of_nonpos (sub_nonpos.mpr h')]
      rw [min_eq_left h'] at h₂
      linarith only [h₁, h₂, h₃]
    · rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
      rw [min_eq_right h'] at h₂
      linarith only [h₁, h₂, h₄]

theorem weight_dominates {a b d : ℝ} (hd : d ≤ 1) :
    a * d ≤ weight a b d := by
  unfold weight
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h) hd]

theorem weight_upper {a b d : ℝ} (hd : 0 ≤ d) :
    weight a b d ≤ |a-b| + a * d :=
  add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left a b) hd) _

def offset (a : α → ℝ) (d : α → α → ℝ) (i j : α) :=
  discount s (d i j) + weight (a i) (a j) (d i j)

theorem offset_eq (a : α → ℝ) (d : α → α → ℝ) (x : α → ℝ) (i j : α) :
    edge (offset s a d) x i j = birthMetric s (a i) (a j) (d i j) (x i - x j) := by
  simp only [edge, offset, weight, birthMetric, add_assoc]

theorem offset_zero_pair {a : α → ℝ} {d : α → α → ℝ} {i j : α}
    (ha : a i = a j) (hd : d i j = 0) : offset s a d i j = 0 := by
  simp [offset, weight, ha, hd, discount_zero]

theorem offset_pseudo {a : α → ℝ} {d : α → α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hd : IsPseudometric d) (hd' : ∀ i j, d i j ≤ 1) :
    IsPseudometric (offset s a d) where
  self i := offset_zero_pair s rfl (hd.self i)
  symm i j := by rw [offset, offset, hd.symm, weight, weight, abs_sub_comm, min_comm]
  triangle i j k := by
    have h₁ := (discount_mono s (hd.triangle i j k)).trans
      (discount_add s (hd.nonneg i j) (hd.nonneg j k))
    have h₂ := weight_triangle (hd.triangle i j k) (hd' i k)
      (hd.nonneg i j) (hd.nonneg j k) (ha i) (ha j) (ha k)
    unfold offset
    linarith only [h₁, h₂]

theorem discount_offset {a : α → ℝ} {d : α → α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hd : IsPseudometric d) (i j : α) : discount s (d i j) ≤ offset s a d i j :=
  le_add_of_nonneg_right (add_nonneg (abs_nonneg _)
    (mul_nonneg (le_min (ha i) (ha j)) (hd.nonneg i j)))

/-- The list of nominal supports at a particular visit. -/
structure Supports (α ι : Type*) where
  r : ι → ℝ
  lo : ∀ k, 0 ≤ r k
  hi : ∀ k, r k ≤ 8
  exterior : ι → Finset α
  has : ∀ k, (exterior k).Nonempty

def build (a : α → ℝ) (ha : ∀ i, 0 ≤ a i) (d : α → α → ℝ)
    (hd : IsPseudometric d) (hd' : ∀ i j, d i j ≤ 1) (S : Supports α ι) :
    Geometry α ι where
  base := offset s a d
  raw := d
  base_pseudo := offset_pseudo s ha hd hd'
  raw_pseudo := hd
  factor := S.r
  factor_nonneg := S.lo
  outside := S.exterior
  available := S.has

theorem separation [Fintype ι] {a : α → ℝ} {d : α → α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hd : IsPseudometric d) (hd' : ∀ i j, d i j ≤ 1) (S : Supports α ι)
    (P : Snapshot α) (hR : P.R ≤ s.p (-31360000)) {ε : ℝ} (hε : s.p (-4) ≤ ε) :
    P.Separation (build s a ha d hd hd' S) ε (s.p (-960000)) (s.p (-30432000)) := by
  have he := (s.nn _).trans hε
  constructor
  · intro i j h
    have h₁ := (discount_short s (hd.nonneg i j) h).trans (discount_offset s ha hd i j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ he)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hd.nonneg i j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hε (s.nn _))
    rw [s.mul]
    change 12 * s.p (-960000) ≤ s.p (-800004)
    linarith only [s.nn (-960000), s.step_le (show (-960000:ℤ) < -800004 by decide)]
  · intro i j h
    have h₁ := (discount_long s (show s.p (-30432000) ≤ d i j from h.le)).trans
      (discount_offset s ha hd i j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ he)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hε (s.nn _))
    rw [s.mul]
    change 18 * P.R ≤ s.p (-31232004)
    linarith only [hR, s.nn (-31360000), s.step_le (show (-31360000:ℤ) < -31232004 by decide)]

end
end SFM.CenterUpdate
