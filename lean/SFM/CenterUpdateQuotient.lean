module

public import SFM.CenterUpdateCurrent

/-!
# Direct quotient estimates, seams and internal contrast

The comparison of the quotient metric with the individual one is only
needed off the seams of surviving slabs. On each seam both labels are
unmarked, so the ordinary contrast test gives the stronger bound directly.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current
open Finset Budget
open scoped Classical
noncomputable section

variable {V Ω σ κ : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    (H : Current s V Ω σ κ) {i j : V}

theorem seam_free (hi : H.treated i) (h : H.M i j ≤ s.p (-31999679)/4) : j ∉ H.marks := by
  intro hj
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hi
  have hh : 13 * s.p (-31360000) ≤ |H.q j - H.q i| :=
    H.intervals.away_mark H.rounding H.trial (s.mono (by decide)) (s.mono (by decide))
      hj (H.intervals.tag_some.mp hz)
  rw [abs_sub_comm] at hh
  have hl : |H.q i - H.q j| / 16 ≤ H.M i j := H.G.gap_le _ _ _
  linarith only [hh,hl,h,s.mono (show (-31999679 : ℤ) ≤ -31360000 by decide),
    s.positive (-31360000)]

theorem both_free (ht : H.treated i ∨ H.treated j)
    (h : H.M i j ≤ s.p (-31999679)/4) : i ∉ H.marks ∧ j ∉ H.marks := by
  rcases ht with ht | ht
  · exact ⟨H.tag_free ht,H.seam_free ht h⟩
  · have hh : H.M j i = H.M i j := (H.G.pseudo H.q).symm _ _
    exact ⟨H.seam_free ht (hh.le.trans h),H.tag_free ht⟩

theorem seam_birth (ht : H.treated i ∨ H.treated j)
    (h : H.M i j ≤ s.p (-31999679)/4) : H.birth.d i j ≤ 2 * s.p (-31168000) := by
  obtain ⟨hi,hj⟩ := H.both_free ht h
  have hh := (H.birth.off_gap H.reset H.marks H.base_fresh (xi_small s)
    (H.base_mass.trans (reject_small s)) (b_small s) H.base_off hi hj).1
  linarith only [hh,H.short h,s.nn (-31168000)]

theorem within {i j : V} (hi : H.live i) (hj : H.live j) (hi' : i ∉ H.marks)
    (hj' : j ∉ H.marks) :
    (H.birth.d i j ≤ s.p (-31648000) → |H.e i - H.e j| ≤ 9 * s.p (-32608000)) ∧
    (H.birth.d i j ≤ 8 * s.p (-31168000) → |H.e i - H.e j| ≤ s.p (-32000704) / 4) :=
  H.birth.within_scaled H.now H.marks s H.fresh (xi_small s) (H.mass.trans (reject_small s))
    H.off hi' hj' (H.interior hi).1 (H.interior hi).2 (H.interior hj).1 (H.interior hj).2
    H.trial.fixed

theorem seam (hi : H.live i) (hj : H.live j) (ht : H.treated i ∨ H.treated j)
    (h : H.M i j ≤ s.p (-31999679)/4) : |H.e i - H.e j| ≤ s.p (-32000704)/4 := by
  obtain ⟨hi',hj'⟩ := H.both_free ht h
  exact (H.within hi hj hi' hj').2
    (by linarith only [H.seam_birth ht h,s.nn (-31168000)])

theorem far_metric (h : s.p (-31999679)/4 < H.M i j) :
    H.G.metric H.c i j ≤ 2 * H.M i j := by
  have hw : s.p (-31999680) ≤ H.M i j := by
    linarith only [h,s.nn (-31999680),s.step_le (show (-31999680 : ℤ) < -31999679 by decide)]
  exact H.intervals.far H.rounding H.G H.trial (s.mono (by decide)) (s.mono (by decide)) hw

theorem singles_metric (hi : ¬H.treated i) (hj : ¬H.treated j)
    (hd : H.now.raw i j ≠ 0) (h : H.M i j ≤ s.p (-31999679)/4) :
    H.G.metric H.c i j ≤ 3 * H.M i j := by
  have hh : H.G.metric H.c i j ≤ 2 * H.M i j + s.p (-32000383)/4 :=
    H.intervals.singletons H.rounding H.G H.trial (s.mono (by decide)) (s.mono (by decide))
      (s.nn _) (not_ne_iff.mp hi) (not_ne_iff.mp hj) (H.short_low h)
  linarith only [hh,H.floor hd, s.nn (-32000383),
    s.mono (show (-32000383 : ℤ) ≤ -32000320 by decide)]

theorem ordinary_bound (h : H.G.metric H.c i j ≤ 3 * H.M i j) :
    |H.e i - H.e j| ≤ s.p (-3) / 2 * H.M i j := by
  have hn : 0 ≤ H.M i j := (H.G.pseudo H.q).nonneg _ _
  linarith only [H.active_distance i j,mul_le_mul_of_nonneg_left h (s.nn (-3)),
    mul_nonneg (s.nn (-3)) hn]

theorem direct (hi : H.live i) (hj : H.live j) (hd : H.now.raw i j ≠ 0) :
    |H.e i - H.e j| ≤ s.p (-3) / 2 * H.M i j := by
  rcases le_or_gt (H.M i j) (s.p (-31999679)/4) with h | h
  · by_cases ht : H.treated i ∨ H.treated j
    · refine (H.seam hi hj ht h).trans (le_trans ?_
        (mul_le_mul_of_nonneg_left (H.floor hd) (div_nonneg (s.nn _) (by norm_num))))
      rw [div_mul_eq_mul_div,s.mul]
      change s.p (-32000704) / 4 ≤ s.p (-32000323) / 2
      linarith only [s.mono (show (-32000704 : ℤ) ≤ -32000323 by decide),s.nn (-32000704)]
    · exact H.ordinary_bound (H.singles_metric (not_or.mp ht).1 (not_or.mp ht).2 hd h)
  · exact H.ordinary_bound (by linarith only [H.far_metric h,h,s.nn (-31999679)])

theorem rounding_lip (hd : H.now.raw i j ≠ 0) :
    |(H.score i - H.q i) - (H.score j - H.q j)| ≤ s.p (-3) / 2 * H.M i j := by
  have hh := abs_sub (H.score i - H.q i) (H.score j - H.q j)
  rw [abs_sub_comm (H.score i),abs_sub_comm (H.score j)] at hh
  refine hh.trans (le_trans (add_le_add (H.rounded i) (H.rounded j))
    (le_trans ?_ (mul_le_mul_of_nonneg_left (H.floor hd)
      (div_nonneg (s.nn _) (by norm_num)))))
  rw [div_mul_eq_mul_div,s.mul]
  change s.p (-32000383) + s.p (-32000383) ≤ s.p (-32000323) / 2
  linarith only [s.step_le (show (-32000383 : ℤ) < -32000323 by decide),s.nn (-32000383)]

theorem live_treated (hi : H.treated i) : H.live i := by
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hi
  have hb := (H.intervals.tag_some.mp hz).1
  have hc := H.trial.fixed i (H.tag_free hi)
  obtain ⟨hn,hu⟩ := H.now.q_range i
  constructor
  · by_contra! ht
    have he : H.c i = H.now.q i := H.correct.pinned
      (by have := s.nn (-3); positivity) (by linarith only [s.small (show (-3 : ℤ) < 0 by decide)])
      i (Or.inl (le_antisymm ht hn))
    linarith only [he,hc,ht,H.intervals.lower z,hb.1,s.positive (-31999680)]
  · by_contra! ht
    have he : H.c i = H.now.q i := H.correct.pinned
      (by have := s.nn (-3); positivity) (by linarith only [s.small (show (-3 : ℤ) < 0 by decide)])
      i (Or.inr (le_antisymm hu ht))
    linarith only [he,hc,ht,H.intervals.upper z,hb.2,s.positive (-31999680)]

theorem edge_near (hi : H.live i) :
    min (H.now.q i) (1 - H.now.q i) / 2 ≤ min (H.c i) (1 - H.c i) := by
  have he : |H.now.q i - H.c i| ≤ radius (H.c i) :=
    (H.active_radius i).trans (mul_le_of_le_one_left (radius_nonneg (H.trial.range i))
      (by linarith only [s.small (show (-3 : ℤ) < 0 by decide)]))
  unfold radius at he
  have hl := H.live_floor hi
  apply le_min
  · linarith only [(abs_sub_le_iff.mp he).1,min_le_left (H.c i) (1-H.c i),
      min_le_left (H.now.q i) (1-H.now.q i),hl,s.nn (-32000064)]
  · linarith only [(abs_sub_le_iff.mp he).2,min_le_right (H.c i) (1-H.c i),
      min_le_right (H.now.q i) (1-H.now.q i),hl,s.nn (-32000064)]

theorem angle_radius (hi : H.live i) :
    radius (H.c i) ≤ 4 * radius (H.q i) ∧ radius (H.q i) ≤ 4 * radius (H.c i) := by
  by_cases ht : H.treated i
  · obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp ht
    have hb := H.intervals.tag_some.mp hz
    obtain ⟨ha,hu⟩ := H.intervals.mid_inside z
    have hh : |H.q i - H.intervals.mid z| ≤ s.p (-32000383) :=
      H.intervals.angle_mid H.rounding H.trial hb
    have hζ := s.step_le (show (-32000383 : ℤ) < -31999680 by decide)
    have h₁ : s.p (-31999680)/2 ≤ min (H.c i) (1-H.c i) := by
      rw [H.trial.fixed i (H.tag_free ht)]
      exact le_min ((H.intervals.lower z).trans hb.1.1)
        (by linarith only [hb.1.2,H.intervals.upper z])
    have h₂ : s.p (-31999680)/2 ≤ min (H.q i) (1-H.q i) := by
      apply le_min
      · linarith only [(abs_sub_le_iff.mp hh).2,ha,H.intervals.lower z,hζ,s.nn (-32000383)]
      · linarith only [(abs_sub_le_iff.mp hh).1,hu,H.intervals.upper z,hζ,s.nn (-32000383)]
    have hh' : |H.c i - H.q i| ≤ s.p (-31999680) := by
      rw [H.trial.fixed i (H.tag_free ht)]
      apply abs_le.mpr
      have hhi := H.intervals.narrow z
      unfold Slabs.mid at hh
      constructor <;> linarith only [(abs_sub_le_iff.mp hh).1,(abs_sub_le_iff.mp hh).2,
        hb.1.1,hb.1.2,hhi,hζ,s.nn (-32000383)]
    have hl := (radius_lip (H.c i) (H.q i)).trans (div_le_div_of_nonneg_right hh' (by norm_num))
    unfold radius at hl ⊢
    constructor <;> linarith only [(abs_sub_le_iff.mp hl).1,(abs_sub_le_iff.mp hl).2,h₁,h₂,
      s.nn (-31999680)]
  · have hh : |H.q i - H.c i| ≤ s.p (-32000383) :=
      H.intervals.angle_single H.rounding H.trial (not_ne_iff.mp ht)
    have hl := (radius_lip (H.q i) (H.c i)).trans (div_le_div_of_nonneg_right hh (by norm_num))
    unfold radius at hl ⊢
    constructor <;> linarith only [(abs_sub_le_iff.mp hl).1,(abs_sub_le_iff.mp hl).2,
      H.edge_near hi,H.live_floor hi,s.step_le (show (-32000383 : ℤ) < -32000064 by decide),
      s.nn (-32000383)]

theorem radius_floor (hi : H.live i) : s.p (-32000320) ≤ radius (H.q i) := by
  have hh := (H.angle_radius hi).1
  unfold radius at hh ⊢
  linarith only [hh,H.edge_near hi,H.live_floor hi,s.nn (-32000320),
    s.step_le (show (-32000320 : ℤ) < -32000319 by decide),
    s.step_le (show (-32000319 : ℤ) < -32000064 by decide)]

theorem end_bound (hi : H.live i) : |H.e i| ≤ s.p (-3)/2 * radius (H.q i) := by
  linarith only [H.active_radius i,mul_le_mul_of_nonneg_left (H.angle_radius hi).1 (s.nn (-3))]

theorem capped (hi : H.live i) (hj : H.live j) (hd : H.now.raw i j ≠ 0) :
    |H.e i - H.e j| ≤ s.p (-3) / 2 * H.G.capped H.q i j := by
  rw [Geometry.capped,shortcut,mul_min_of_nonneg _ _ (div_nonneg (s.nn _) (by norm_num))]
  exact le_min (H.direct hi hj hd) ((abs_sub _ _).trans
    (by linarith only [H.end_bound hi,H.end_bound hj]))

end
end SFM.CenterUpdate.Current
