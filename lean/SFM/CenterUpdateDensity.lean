module

public import SFM.CenterUpdateFreeze

/-!
# The birth coefficient from the population of active labels

Use the distance to the set of real points seeing the required number
of active labels. The definition includes the empty-population case.
All distances and both Lipschitz bounds use the same interpolation.
-/

@[expose] public section
namespace SFM.CenterUpdate.Density
open Finset Budget
open scoped Classical
noncomputable section

variable {α Ω : Type*} [Fintype Ω]

def away (D : Set ℝ) (x : ℝ) := sInf ((fun y => |x-y|) '' D)

theorem away_le {D : Set ℝ} (x : ℝ) {y : ℝ} (hy : y ∈ D) : away D x ≤ |x-y| :=
  csInf_le ⟨0, by rintro _ ⟨z,_,rfl⟩; exact abs_nonneg _⟩ ⟨y,hy,rfl⟩

theorem away_left {D : Set ℝ} (h : D.Nonempty) (x y : ℝ) :
    away D x - away D y ≤ |x-y| := by
  rw [sub_le_comm]
  apply le_csInf (h.image _)
  rintro _ ⟨z,hz,rfl⟩
  linarith only [away_le x hz, abs_sub_le x y z]

theorem away_lip {D : Set ℝ} (h : D.Nonempty) (x y : ℝ) :
    |away D x - away D y| ≤ |x-y| :=
  abs_sub_le_iff.mpr ⟨away_left h x y, (away_left h y x).trans_eq (abs_sub_comm y x)⟩

variable (s : Scale) (u : Visit α Ω) (active : Finset α)

/-- The lower bound on the integer cardinality is equivalent to
rounding the population threshold up to an integer. -/
def dense : Set ℝ :=
  {x | ∃ W : Finset α, W ⊆ active ∧ s.p 31680000 ≤ W.card ∧
      ∀ i ∈ W, |x - u.p i| ≤ s.p (-960000)/20}

def ramp (D : Set ℝ) (x : ℝ) :=
  if D.Nonempty then clip (10 * away D x / s.p (-960000) - 1) else 1

theorem ramp_range (D : Set ℝ) (x : ℝ) : 0 ≤ ramp s D x ∧ ramp s D x ≤ 1 := by
  unfold ramp
  split
  · exact clip_range _
  · exact ⟨zero_le_one, le_rfl⟩

theorem ramp_lip (D : Set ℝ) (x y : ℝ) :
    |ramp s D x - ramp s D y| ≤ 10 / s.p (-960000) * |x-y| := by
  have hb := s.positive (-960000)
  by_cases h : D.Nonempty
  · simp only [ramp, ite_eq_left h]
    refine (clip_lip _ _).trans ?_
    rw [show 10 * away D x / s.p (-960000) - 1 - (10 * away D y / s.p (-960000) - 1) =
        10 / s.p (-960000) * (away D x - away D y) by ring,
      abs_mul, abs_of_pos (show 0 < 10 / s.p (-960000) by positivity)]
    exact mul_le_mul_of_nonneg_left (away_lip h x y) (by positivity)
  · simp only [ramp, ite_eq_right h, sub_self, abs_zero]
    positivity

theorem ramp_near {D : Set ℝ} {x y : ℝ} (hy : y ∈ D)
    (h : |x-y| ≤ s.p (-960000)/10) : ramp s D x = 0 := by
  have hh : 10 * away D x / s.p (-960000) ≤ 1 := by
    apply (div_le_iff₀ (s.positive _)).mpr
    linarith only [away_le x hy,h]
  rw [ramp, ite_eq_left (show D.Nonempty from ⟨y,hy⟩), clip,
    max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hh))]

theorem ramp_low {D : Set ℝ} {x : ℝ} (h : ramp s D x < 1) :
    ∃ y ∈ D, |x-y| < s.p (-960000)/5 := by
  by_cases hd : D.Nonempty
  · have hd' : away D x < s.p (-960000)/5 := by
      by_contra! hn
      have ht : 1 ≤ 10 * away D x / s.p (-960000) - 1 := by
        have hs : 2 ≤ 10 * away D x / s.p (-960000) :=
          (le_div_iff₀ (s.positive _)).mpr (by linarith only [hn])
        linarith only [hs]
      rw [ramp, ite_eq_left hd, clip, min_eq_left ht, max_eq_right zero_le_one] at h
      exact lt_irrefl _ h
    obtain ⟨_,⟨y,hy,rfl⟩,ht⟩ := exists_lt_of_csInf_lt (hd.image _) hd'
    exact ⟨y,hy,ht⟩
  · rw [ramp, ite_eq_right hd] at h
    exact (lt_irrefl _ h).elim

/-- The logarithm of a_max divided by a_min. -/
def slope := Real.log (s.p 128256)

theorem slope_nn : 0 ≤ slope s :=
  Real.log_nonneg (s.pzero ▸ s.mono (show (0 : ℤ) ≤ 128256 by decide))

def coeff (D : Set ℝ) (x : ℝ) :=
  s.p (-16000256) * Real.exp (slope s * ramp s D x)

theorem coeff_high {D : Set ℝ} {x : ℝ} (h : ramp s D x = 1) :
    coeff s D x = s.p (-15872000) := by
  rw [coeff, h, mul_one, slope, Real.exp_log (s.positive _), s.mul]
  rfl

theorem coeff_range (D : Set ℝ) (x : ℝ) :
    s.p (-16000256) ≤ coeff s D x ∧ coeff s D x ≤ s.p (-15872000) := by
  have hh : s.p (-16000256) * Real.exp (slope s) = s.p (-15872000) := by
    rw [slope, Real.exp_log (s.positive _), s.mul]
    rfl
  constructor
  · exact le_mul_of_one_le_right (s.nn _) (Real.one_le_exp_iff.mpr
      (mul_nonneg (slope_nn s) (ramp_range s D x).1))
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (slope_nn s) (ramp_range s D x).2)) (s.nn _)).trans_eq hh

theorem log_lip (D : Set ℝ) (x y : ℝ) :
    |Real.log (coeff s D x) - Real.log (coeff s D y)| ≤
      slope s * (10 / s.p (-960000)) * |x-y| := by
  rw [coeff, coeff, Real.log_mul (s.positive _).ne' (Real.exp_pos _).ne',
    Real.log_mul (s.positive _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (slope_nn s), mul_assoc]
  exact mul_le_mul_of_nonneg_left (ramp_lip s D x y) (slope_nn s)

theorem exp_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x * |Real.log x - Real.log y| := by
  have h := Real.add_one_le_exp (Real.log y - Real.log x)
  rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy] at h
  have hl := (le_div_iff₀ hx).mp h
  linarith only [hl, mul_le_mul_of_nonneg_left (le_abs_self (Real.log x - Real.log y)) hx.le]

theorem slope_bound : s.p (-15872000) * (slope s * (10 / s.p (-960000))) ≤ s.p (-256) := by
  have hb := s.positive (-960000)
  rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hb, s.mul]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_self (s.nn 128256)) (s.nn (-15872000))
  rw [s.mul] at h
  unfold slope
  linarith only [h, s.nn (-15872000 + 128256),
    s.step_le (show (-15872000 : ℤ) + 128256 < -256 + -960000 by decide)]

theorem coeff_left (D : Set ℝ) (x y : ℝ) :
    coeff s D x - coeff s D y ≤ s.p (-256) * |x-y| := by
  have hp (t : ℝ) : 0 < coeff s D t := (s.positive _).trans_le (coeff_range s D t).1
  refine (exp_gap (hp x) (hp y)).trans ((mul_le_mul (coeff_range s D x).2
    (log_lip s D x y) (abs_nonneg _) (s.nn _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (slope_bound s) (abs_nonneg _)

theorem coeff_lip (D : Set ℝ) (x y : ℝ) :
    |coeff s D x - coeff s D y| ≤ s.p (-256) * |x-y| := by
  refine abs_sub_le_iff.mpr ⟨coeff_left s D x y, ?_⟩
  rw [abs_sub_comm]
  exact coeff_left s D y x

def birth : Coefficients s u where
  a i := coeff s (dense s u active) (u.p i)
  lo _ := (coeff_range s _ _).1
  hi _ := (coeff_range s _ _).2
  lip _ _ := coeff_lip s _ _ _

theorem populated (i : α) :
    s.p (-15872000) ≤ (birth s u active).a i ∨
    ∃ W : Finset α, W ⊆ active ∧ s.p 31680000 ≤ W.card ∧
      ∀ k ∈ W, |u.p i - u.p k| ≤ s.p (-960000) / 4 := by
  rcases (ramp_range s (dense s u active) (u.p i)).2.eq_or_lt with h | h
  · exact Or.inl (coeff_high s h).ge
  right
  obtain ⟨x,⟨W,hw,hc,hnear⟩,hh⟩ := ramp_low s h
  refine ⟨W,hw,hc,fun k hk => ?_⟩
  linarith only [abs_sub_le (u.p i) x (u.p k), hnear k hk, hh]

theorem cluster {W : Finset α} (hw : W ⊆ active) (hc : s.p 31680000 ≤ W.card)
    {a b : ℝ} (hab : b - a ≤ s.p (-960000) / 20)
    (hi : ∀ k ∈ W, a ≤ u.p k ∧ u.p k ≤ b)
    {x : ℝ} (hx : a - s.p (-960000) / 20 ≤ x) (hx' : x ≤ b + s.p (-960000) / 20) :
    coeff s (dense s u active) x = s.p (-16000256) := by
  have hd : (a+b)/2 ∈ dense s u active := by
    refine ⟨W,hw,hc,fun k hk => abs_le.mpr ?_⟩
    have hh := hi k hk
    constructor <;> linarith only [hh.1, hh.2, hab, s.nn (-960000)]
  have hh : |x-(a+b)/2| ≤ s.p (-960000)/10 := by
    apply abs_le.mpr
    constructor <;> linarith only [hx,hx',hab,s.nn (-960000)]
  rw [coeff, ramp_near s hd hh, mul_zero, Real.exp_zero, mul_one]

end
end SFM.CenterUpdate.Density
