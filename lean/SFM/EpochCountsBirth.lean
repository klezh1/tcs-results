module
public import SFM.EpochCounts

/-!
# Birth coefficients and the three ways to pay for a support edge

The small-distance crossover in the proof is k⁻⁸ρ⁻¹⁶. We use the
equivalent lower bound min(a_max t, ψ(s₀)), valid at all distances.
Clock charges cover the first branch. A gap of at least b/20 pays in
squares. For all other edges the two birth means share enough witnesses
to pay in endpoint-specific Huber rows.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable (s : Scale)

/-- The discount in §7 with the factor 1 / √n taken outside the root. -/
def discount (d : ℝ) :=
  min (s.p (-256) * d)
    (min (s.p (-16000256) * Real.sqrt d)
      (s.p (-32000320) + s.p (-800000) * d))

def birthMetric (u v d t : ℝ) :=
  discount s d + |u - v| + min u v * d + |t| / 16

theorem discount_lower {d : ℝ} (hd : 0 ≤ d) :
    min (s.p (-15872000) * d) (s.p (-16128512)) ≤ discount s d := by
  refine le_min ((min_le_left _ _).trans
    (mul_le_mul_of_nonneg_right (s.mono (by decide)) hd)) (le_min ?_ ?_)
  · rcases le_total d (s.p (-256512)) with hl | hh
    · refine (min_le_left _ _).trans ?_
      rw [← Real.mul_self_sqrt hd, Real.sqrt_mul_self (Real.sqrt_nonneg _), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hr : Real.sqrt d ≤ s.p (-128256) := by
        rw [Real.sqrt_le_iff]
        exact ⟨s.nn _, by rw [sq, s.mul]; exact hl⟩
      exact s.combine hr (by decide)
    · refine (min_le_right _ _).trans ?_
      have hr : s.p (-128256) ≤ Real.sqrt d := by
        apply (Real.le_sqrt (s.nn _) hd).mpr
        rw [sq, s.mul]
        exact hh
      exact (show s.p (-16128512) = s.p (-16000256) * s.p (-128256) by rw [s.mul]; rfl).le.trans
        (mul_le_mul_of_nonneg_left hr (s.nn _))
  · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right
      (s.mono (by decide)) hd).trans (le_add_of_nonneg_left (s.nn _)))

theorem metric_lower {u v d t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    discount s d ≤ birthMetric s u v d t ∧
    u * d ≤ birthMetric s u v d t ∧ |t| / 16 ≤ birthMetric s u v d t := by
  have hp := (le_min (mul_nonneg (s.nn (-15872000)) hd) (s.nn (-16128512))).trans
    (discount_lower s hd)
  have hc : u * d ≤ |u - v| + min u v * d := by
    rcases le_total u v with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr h) hd']
  have hmn := mul_nonneg (le_min hu hv) hd
  unfold birthMetric
  constructor
  · linarith [abs_nonneg t, abs_nonneg (u-v)]
  constructor <;> linarith [abs_nonneg t, abs_nonneg (u-v)]

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N : ℕ}

namespace Calendar
variable (C : Calendar H L E N) (X : L → Ω → Bool)

/-- The birth density property only needs to be known at the endpoint
of a selected edge. Witnesses can include inactive labels provided their
means meet the same distance condition. -/
def Density (e : E) (a : Ω) (i : L) (u : ℝ) :=
  s.p (-15872000) ≤ u ∨ ∃ W : Finset L,
    s.p 31680000 ≤ W.card ∧ ∀ k ∈ W, |C.old X e a i - C.old X e a k| ≤ s.p (-960000) / 4

/-- The age condition fails for a pair of unmatched labels. -/
def Violation (a : Ω) (p : MatchedPair L) (r : ℝ) : Prop :=
  ∃ e, C.Sees a e p ∧ ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ C.Density s X e a p.left u ∧
    s.p (-4) * (birthMetric s u v
      ((H.frame X p.birth a).d p.left p.right)
      ((H.frame X p.birth a).b p.left p.right)
      + r * (H.frame X p.birth a).d p.left p.right) <
    |(H.frame X p.chosen a).b p.left p.right -
     (H.frame X p.birth a).b p.left p.right|

variable [Fintype L]

def cost (i : L) (e : E) (a : Ω) :=
  s.p 1920013 * C.squareCost X i e a + s.p (-380000) * C.rowCost X (s.p (-960000)) i e a

theorem cost_nn (i : L) (e : E) (a : Ω) : 0 ≤ C.cost s X i e a :=
  add_nonneg (mul_nonneg (s.nn _) (sq_nonneg _))
    (mul_nonneg (s.nn _) (C.row_nn X (s.positive _) _ _ _))

private theorem square_paid {a : Ω} {p : MatchedPair L} {e : E} (hp : C.Sees a e p)
    (hm : s.p (-960006) ≤ |(H.frame X p.chosen a).b p.left p.right -
      (H.frame X p.birth a).b p.left p.right|) :
    1 ≤ C.cost s X p.left e a + C.cost s X p.right e a := by
  have h := mul_le_mul_of_nonneg_left (C.square_payment X (s.positive _) hp hm) (s.nn 1920013)
  rw [sq, s.mul, s.mul] at h
  have hc : 32 ≤ s.p 1 := by simpa [Budget.Scale.p] using s.step
  change s.p 1 ≤ _ at h
  unfold cost
  linarith only [hc, h, mul_nonneg (s.nn (-380000))
    (C.row_nn X (s.positive (-960000)) p.left e a), mul_nonneg (s.nn (-380000))
    (C.row_nn X (s.positive (-960000)) p.right e a)]

private theorem dense_paid {a : Ω} {p : MatchedPair L} {e : E} (hp : C.Sees a e p)
    (hm : s.p (-16128516) ≤ |(H.frame X p.chosen a).b p.left p.right -
      (H.frame X p.birth a).b p.left p.right|)
    {W : Finset L} (hc : s.p 31680000 ≤ W.card)
    (hw : Witnesses (s.p (-960000)) (C.old X e a) p.left p.right W) :
    1 ≤ C.cost s X p.left e a + C.cost s X p.right e a := by
  have h := mul_le_mul_of_nonneg_left
    (C.dense_payment X (s.positive _) (s.positive _) (s.mono (by decide)) hp hw hc hm)
    (s.nn (-380000))
  have haux : 1 ≤ s.p (-380000) *
      (s.p 31680000 * (s.p (-16128516) ^ 2 / (4 * s.p (-960000)))) := by
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) (s.positive _)),
      one_mul, sq, s.mul, s.mul, s.mul]
    change 4 * s.p (-960000) ≤ s.p (-957032)
    exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 32) (s.nn _)).trans
      (s.step_le (by decide))
  unfold cost
  linarith only [haux, h, mul_nonneg (s.nn 1920013)
    (show 0 ≤ C.squareCost X p.left e a from sq_nonneg _), mul_nonneg (s.nn 1920013)
    (show 0 ≤ C.squareCost X p.right e a from sq_nonneg _)]

theorem classify {a : Ω} (ha : 0 < H.μ.p a) {p : MatchedPair L} {r : ℝ}
    (hr : 0 ≤ r) (h : C.Violation s X a p r) :
    s.p (-15872004) * (H.frame X p.birth a).d p.left p.right <
      |(H.frame X p.chosen a).b p.left p.right - (H.frame X p.birth a).b p.left p.right| ∨
    ∃ e, C.Sees a e p ∧ 1 ≤ C.cost s X p.left e a + C.cost s X p.right e a := by
  obtain ⟨e, he, u, v, hu, hv, hw, hm⟩ := h
  let d := (H.frame X p.birth a).d p.left p.right
  let t := (H.frame X p.birth a).b p.left p.right
  let M := birthMetric s u v d t
  let z := |(H.frame X p.chosen a).b p.left p.right - t|
  have hd : 0 ≤ d := by
    unfold d
    rw [H.frame_d]
    exact prob_nonneg (kernel_nonneg _ _ _) _
  have hd' : d ≤ 1 := by
    unfold d
    rw [H.frame_d]
    exact prob_le_one (kernel_nonneg _ _ _) (kernel_total H.μ _ ha) _
  have ht : s.p (-4) * M < z := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hr hd)) (s.nn _)) hm
  obtain ⟨h₁, h₂, h₃⟩ := metric_lower (t := t) s hu hv hd hd'
  have fast (hfast : s.p (-15872000) * d ≤ M) : s.p (-15872004) * d < z := by
    have h' := (mul_le_mul_of_nonneg_left hfast (s.nn (-4))).trans_lt ht
    rw [← mul_assoc, s.mul] at h'
    exact h'
  rcases hw with hh | ⟨W, hc, hw⟩
  · exact Or.inl (fast ((mul_le_mul_of_nonneg_right hh hd).trans h₂))
  rcases le_total (s.p (-15872000) * d) (s.p (-16128512)) with hsmall | hbig
  · have h' := discount_lower s hd
    rw [min_eq_left hsmall] at h'
    exact Or.inl (fast (h'.trans h₁))
  refine Or.inr ⟨e, he, ?_⟩
  rcases le_total (s.p (-960000) / 20) |t| with gap | close
  · apply C.square_paid s X he
    have hsl : 320 * s.p (-960002) ≤ s.p (-960000) := by
      linarith only [s.nn (-960002), s.step_le (show (-960002:ℤ) < -960001 by decide),
        s.step_le (show (-960001:ℤ) < -960000 by decide)]
    have hq : s.p (-960002) ≤ M := by unfold M; linarith only [gap, hsl, h₃]
    have hh := (mul_le_mul_of_nonneg_left hq (s.nn (-4))).trans ht.le
    rw [s.mul] at hh
    exact hh
  · apply C.dense_paid s X he _ hc
    · intro k hk
      have hgap : |C.old X e a p.left - C.old X e a p.right| ≤ s.p (-960000) / 20 := by
        rw [C.old_contrast, he.1]
        exact close
      have hl := hw k hk
      have hb := s.nn (-960000)
      exact ⟨by linarith, by
        rw [abs_sub_comm]
        linarith only [hgap, hl, hb,
          abs_sub_le (C.old X e a k) (C.old X e a p.left) (C.old X e a p.right),
          abs_sub_comm (C.old X e a k) (C.old X e a p.left)]⟩
    · have h' := discount_lower s hd
      rw [min_eq_right hbig] at h'
      have hh := (mul_le_mul_of_nonneg_left (h'.trans h₁) (s.nn (-4))).trans ht.le
      rw [s.mul] at hh
      exact hh

end Calendar
end
end SFM.EpochCounts
