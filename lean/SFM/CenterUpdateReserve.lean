module

public import SFM.CenterUpdateCost

/-!
# The geometry of the two reserve competitors

Use the original slab width and clearance. The constants in the
ordering tolerance and the seam threshold leave room for both the
transport shift and the far-pair endpoint perturbation.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset Budget Layers SlabSlack Competitor
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] (P : H.Active α)

theorem radius_member {i : P.Index} {x : α} (hx : x ∈ P.members i) :
    radius (P.angular i) ≤ min (P.individual x) (1-P.individual x) := by
  rw [angular,← P.member_angle hx]
  have hh := (H.angle_radius (P.live x)).2
  unfold radius at hh ⊢
  unfold individual
  linarith only [hh,show 0 ≤ min (H.c (P.vertex x)) (1-H.c (P.vertex x)) from
    le_min (H.trial.range _).1 (sub_nonneg.mpr (H.trial.range _).2)]

theorem cube (i : P.Index) :
    s.p (-1025) * P.cost (some i) none ≤ P.low i + 2 * P.residual i ∧
    P.high i + 2 * P.residual i + s.p (-1025) * P.cost (some i) none ≤ 1 := by
  have h₀ : s.p (-1025) + s.p (-3) ≤ 1 := by
    linarith only [s.small (show (-1025 : ℤ) < 0 by decide),
      s.small (show (-3 : ℤ) < 0 by decide)]
  have hh := mul_le_mul_of_nonneg_right h₀ (P.radius_nonneg i)
  obtain ⟨hl,hu⟩ := abs_le.mp (P.dummy i)
  rw [cost]
  constructor
  · obtain ⟨x,hx,he⟩ := P.minima i
    have ht := (P.radius_member hx).trans (min_le_left _ _)
    unfold individual at ht
    linarith only [he,ht,hh,hl]
  · obtain ⟨x,hx,he⟩ := P.maxima i
    have ht := (P.radius_member hx).trans (min_le_right _ _)
    unfold individual at ht
    linarith only [he,ht,hh,hu]

theorem move_bound (i j : P.Index) :
    |2 * (P.residual i - P.residual j)| ≤ (s.p (-2) - s.p (-1025)) * P.metric i j := by
  have h₀ : s.p (-3) ≤ s.p (-2) - s.p (-1025) := by
    linarith only [s.step_le (show (-3 : ℤ) < -2 by decide),
      s.mono (show (-1025 : ℤ) ≤ -3 by decide),s.nn (-3)]
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [P.move i j,mul_le_mul_of_nonneg_right h₀ (P.metric_pseudo.nonneg i j)]

theorem single_values {i : P.Index} (h : ¬H.treated (P.mark i)) :
    P.low i = P.value i ∧ P.high i = P.value i := by
  obtain ⟨x,hx,he⟩ := P.minima i
  obtain ⟨y,hy,he'⟩ := P.maxima i
  rw [P.marked_none (not_ne_iff.mp h),mem_singleton] at hx hy
  subst x y
  rw [value,H.tag_none h]
  exact ⟨he,he'⟩

theorem single (i j : P.Index) (hi : ¬H.treated (P.mark i)) (hj : ¬H.treated (P.mark j)) :
    P.angular i - P.angular j ≤ P.low i - P.high j + 32 * s.p (-1)/2 * P.metric i j := by
  rw [(P.single_values hi).1,(P.single_values hj).2]
  have hh : s.p (-3)/2 ≤ 32 * s.p (-1)/2 := by
    linarith only [s.mono (show (-3 : ℤ) ≤ -1 by decide),s.nn (-3)]
  linarith only [(abs_sub_le_iff.mp (P.rounding i j)).2,
    mul_le_mul_of_nonneg_right hh (P.metric_pseudo.nonneg i j)]

theorem separated (i j : P.Index) (ht : H.treated (P.mark i) ∨ H.treated (P.mark j))
    (h : P.angular j < P.angular i) : 4 * s.p (-32000704) ≤ P.low i - P.high j := by
  obtain ⟨x,hx,he⟩ := P.minima i
  obtain ⟨y,hy,he'⟩ := P.maxima j
  have ht' : H.treated (P.vertex x) ∨ H.treated (P.vertex y) := by
    unfold Current.treated
    rw [P.member_tag hx,P.member_tag hy]
    exact ht
  have hh : H.q (P.vertex y) < H.q (P.vertex x) := by
    rw [P.member_angle hx,P.member_angle hy]
    exact h
  linarith only [H.gap ht' hh,he,he']

theorem range_near {i : P.Index} {x : α} (hx : x ∈ P.members i) :
    |P.angular i - H.c (P.vertex x)| ≤ 3*s.p (-31999680)/2 := by
  rw [angular,← P.member_angle hx]
  linarith only [abs_sub_le (H.q (P.vertex x)) (H.score (P.vertex x)) (H.c (P.vertex x)),
    H.rounded (P.vertex x),H.score_near (P.vertex x),
    s.step_le (show (-32000383 : ℤ) < -31999680 by decide),s.nn (-32000383)]

theorem far (i j : P.Index) :
    P.angular i - P.angular j ≤ P.low i - P.high j + 3*s.p (-31999680) := by
  obtain ⟨x,hx,he⟩ := P.minima i
  obtain ⟨y,hy,he'⟩ := P.maxima j
  linarith only [(abs_sub_le_iff.mp (P.range_near hx)).1,
    (abs_sub_le_iff.mp (P.range_near hy)).2,he,he']

theorem large (i j : P.Index) (h : s.p (-31999679) / 4 < P.metric i j) :
    3 * s.p (-31999680) ≤ 32 * s.p (-1) / 2 * P.metric i j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le
    (div_nonneg (mul_nonneg (by norm_num) (s.nn _)) (by norm_num)))
  rw [show 32 * s.p (-1) / 2 * (s.p (-31999679) / 4) =
    4 * (s.p (-1) * s.p (-31999679)) by ring,s.mul]
  change 3 * s.p (-31999680) ≤ 4 * s.p (-31999680)
  linarith only [s.nn (-31999680)]

variable [Fintype σ]

theorem reserve : ReserveGeometry P.metric P.cost P.layout.q P.low P.high
    (shift P.layout P.retained P.individual) (fun i => P.layout.leader i ∈ P.layout.treated)
    (32*s.p (-1)) (s.p (-2)) (s.p (-31999679)/4)
    (s.p (-31999680)) (s.p (-32000704)) (s.p (-1025)) := by
  rw [P.shift_eq]
  refine ⟨P.cost_pseudo.nonneg,P.dominated,?_,s.positive _,s.nn _,?_,P.cube,P.move_bound,
    ?_,?_,?_,fun i j _ _ => P.far i j,P.large⟩
  · linarith only [s.mono (show (-2 : ℤ) ≤ -1 by decide),s.nn (-2)]
  · rw [← mul_div_assoc,s.mul]
    change s.p (-32000704) / 4 ≤ s.p (-32000704) / 2
    linarith only [s.nn (-32000704)]
  · intro i j ht h
    have hh := H.seam (P.representative i) (P.representative j)
      (ht.imp (P.treated _).mp (P.treated _).mp) h
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    change |P.residual i - P.residual j| ≤ _ at hh
    linarith only [hh]
  · intro i j hi hj
    exact P.single i j (mt (P.treated _).mpr hi) (mt (P.treated _).mpr hj)
  · intro i j ht _ h
    exact P.separated i j (ht.imp (P.treated _).mp (P.treated _).mp) h

end
end SFM.CenterUpdate.Current.Active
