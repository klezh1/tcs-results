module

public import SFM.CenterUpdateCompare

/-!
# From the ordinary drift and the marking tests to a simultaneous update

The long-pair estimate always compares directly to the birth geometry.
Only short unmarked pairs use both marking tests. A real label against a
constant bit uses the endpoint bound, without requiring a drift test at
that bit.
-/

@[expose] public section
namespace SFM.CenterUpdate.Snapshot

open Finset
open scoped Classical
noncomputable section

variable {α ι : Type*} [Fintype ι] (P : Snapshot α)
variable (B G : Geometry α ι) (ε : ℝ)

/-- Direct comparison, using ordinary information, to any trial point.
This condition will be used again between resets. -/
def DriftBound :=
  ∀ x, P.Trial x → ∀ i j, |P.drift i - P.drift j| ≤ ε / 2 * G.metric x i j + P.R

/-- Ordinary age in the birth geometry and pointwise comparisons of the
raw and base lengths yield the trial bound with no factor for the number
of sparse terms. -/
theorem drift_of_birth {L C : ℝ} (hL : 0 ≤ L) (hL' : 36 * L ≤ 1)
    (hC : 1 ≤ C) (hε : L * C ≤ ε / 2)
    (he : ∀ k, G.outside k ⊆ B.outside k)
    (hb : ∀ i j, B.base i j ≤ C * G.base i j + 8 * (2 * P.R))
    (hr : ∀ i j, B.raw i j ≤ C * G.raw i j + 2 * P.R)
    (hf : B.factor = G.factor) (hf' : ∀ k, B.factor k ≤ 8)
    (hd : ∀ i j, |P.drift i - P.drift j| ≤ L * B.metric P.birth i j) :
    P.DriftBound G ε := by
  intro x hx i j
  have h (u : α) : |P.birth u - x u| ≤ 3 * (2 * P.R) := by
    rw [abs_sub_comm]
    linarith only [hx.nearby u, P.R_nn]
  have h₁ := B.birth_compare G (mul_nonneg (by norm_num) P.R_nn) hC he hb hr hf hf' h i j
  refine (hd i j).trans ((mul_le_mul_of_nonneg_left h₁ hL).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hε ((G.pseudo x).nonneg i j),
    mul_le_mul_of_nonneg_right hL' P.R_nn]

/-- The ordinary and rejected changes at either fixed bit. -/
structure Endpoints : Prop where
  drift_le : ∀ i, |P.drift i| ≤ ε / 2 * radius (P.birth i)
  rejected_le : ∀ i ∉ P.marked, |P.retained i - P.ordinary i| ≤ ε / 2 * radius (P.birth i)

theorem interval_dummy {x : α → ℝ} (hx : P.Trial x) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (h : P.Endpoints ε) (i : α) :
    P.lo i ≤ ε * radius (x i) ∧ -(ε * radius (x i)) ≤ P.hi i := by
  have hd := h.drift_le i
  by_cases hi : i ∈ P.marked
  · rw [lo, Snapshot.hi, ite_eq_left hi, ite_eq_left hi]
    have h₁ : radius (P.birth i) ≤ radius (x i) + 3 * P.R / 16 := by
      have h₂ := (abs_sub_le_iff.mp (radius_lip (x i) (P.birth i))).2
      linarith only [h₂, hx.nearby i]
    have h₂ : |P.drift i| ≤ ε * radius (x i) + 2 * P.R := by
      linarith only [hd, mul_le_mul_of_nonneg_left h₁ he,
        mul_le_mul_of_nonneg_right he' P.R_nn, P.R_nn,
        mul_nonneg he (radius_nonneg (hx.range i))]
    exact ⟨by linarith only [(abs_le.mp h₂).2], by linarith only [(abs_le.mp h₂).1]⟩
  · rw [lo, Snapshot.hi, ite_eq_right hi, ite_eq_right hi, hx.fixed i hi]
    have hs : |P.retained i - P.birth i| ≤ ε * radius (P.birth i) := by
      unfold drift at hd
      linarith only [hd, h.rejected_le i hi, abs_sub_le (P.retained i) (P.ordinary i) (P.birth i)]
    exact ⟨(abs_le.mp hs).2, (abs_le.mp hs).1⟩

theorem interval_marked {x : α → ℝ} (hx : P.Trial x) (he : 0 ≤ ε)
    (hd : P.DriftBound G ε) {i j : α} (hm : i ∈ P.marked ∨ j ∈ P.marked) :
    P.lo i - P.hi j ≤ ε * G.metric x i j := by
  have hh : P.lo i - P.hi j ≤ P.drift i - P.drift j - P.R := by
    unfold lo hi drift
    by_cases h₁ : i ∈ P.marked <;> by_cases h₂ : j ∈ P.marked <;>
      simp only [h₁, h₂, ite_true, ite_false]
    · linarith only [P.R_nn]
    · linarith only [(abs_sub_le_iff.mp (P.changed j)).2]
    · linarith only [(abs_sub_le_iff.mp (P.changed i)).1]
    · exact False.elim (hm.elim h₁ h₂)
  linarith only [hh, (abs_sub_le_iff.mp (hd x hx i j)).1, mul_nonneg he ((G.pseudo x).nonneg i j)]

def interior (i : α) := P.birth i ≠ 0 ∧ P.birth i ≠ 1

/-- At a constant endpoint the dummy bound is already a direct bound. -/
theorem interval_endpoint {x : α → ℝ} (hx : P.Trial x) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (h : P.Endpoints ε) {i j : α} (hi : i ∉ P.marked) (hj : j ∉ P.marked)
    (hb : ¬ P.interior i ∨ ¬ P.interior j) :
    P.lo i - P.hi j ≤ ε * G.metric x i j := by
  have h₀ (a : α) (ha : a ∉ P.marked) (h' : ¬ P.interior a) : radius (x a) = 0 := by
    unfold interior at h'
    push Not at h'
    rw [hx.fixed a ha]
    by_cases ht : P.birth a = 0
    · norm_num [radius, ht]
    · norm_num [radius, h' ht]
  have h₁ : radius (x i) + radius (x j) ≤ G.metric x i j := by
    rcases hb with hh | hh
    · rw [h₀ i hi hh, zero_add]
      have ht := G.radius_triangle x j i
      rwa [h₀ i hi hh, add_zero, (G.pseudo x).symm j i] at ht
    · rw [h₀ j hj hh, add_zero]
      have ht := G.radius_triangle x i j
      rwa [h₀ j hj hh, add_zero] at ht
  linarith only [(P.interval_dummy ε hx he he' h i).1, (P.interval_dummy ε hx he he' h j).2,
    mul_le_mul_of_nonneg_left h₁ he]

variable (b U : ℝ)

/-- A scale lower bound for the frozen base. The short case supplies
slack for both unmarked drift at reset and later changes of the joint
orientation probabilities. The long case pays for the additive error. -/
structure Separation : Prop where
  short : ∀ i j, G.raw i j ≤ U → 12 * b * G.raw i j ≤ ε * G.base i j
  long : ∀ i j, U < G.raw i j → 18 * P.R ≤ ε * G.base i j

theorem long_pair {x : α → ℝ} (hx : P.Trial x) (he : 0 ≤ ε)
    (hd : P.DriftBound G ε) {i j : α} (hb : 18 * P.R ≤ ε * G.base i j) :
    |(P.retained i - x i) - (P.retained j - x j)| ≤ ε * G.metric x i j := by
  have ha (u : α) : |(P.retained u - x u) - P.drift u| ≤ 4 * P.R := by
    unfold drift
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith only [P.changed u, hx.nearby u])
  have hb' : 18 * P.R ≤ ε * G.metric x i j := by
    refine hb.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (G.base_le x i j)) he)
    exact le_add_of_nonneg_right (by positivity)
  have hi := abs_sub_le_iff.mp (ha i)
  have hj := abs_sub_le_iff.mp (ha j)
  have h := abs_sub_le_iff.mp (hd x hx i j)
  exact abs_sub_le_iff.mpr ⟨by linarith only [hi.1, hj.2, h.1, hb'],
    by linarith only [hi.2, hj.1, h.2, hb']⟩

/-- The additional drift comparison for the real labels left unmarked. -/
def Contrast :=
  ∀ i ∉ P.marked, ∀ j ∉ P.marked, P.interior i → P.interior j →
    |(P.retained i - P.birth i) - (P.retained j - P.birth j)| ≤ 12 * b * G.raw i j

theorem compatible (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : P.DriftBound G ε)
    (hp : P.Endpoints ε) (hc : P.Contrast G b) (hs : P.Separation G ε b U)
    (x : α → ℝ) (hx : P.Trial x) : P.Compatible G ε x := by
  refine ⟨fun i => (P.interval_dummy ε hx he he' hp i).1,
    fun i => (P.interval_dummy ε hx he he' hp i).2, fun i j => ?_⟩
  by_cases hm : i ∈ P.marked ∨ j ∈ P.marked
  · exact P.interval_marked G ε hx he hd hm
  obtain ⟨hi, hj⟩ := not_or.mp hm
  by_cases hb : ¬ P.interior i ∨ ¬ P.interior j
  · exact P.interval_endpoint G ε hx he he' hp hi hj hb
  push Not at hb
  rw [lo, Snapshot.hi, ite_eq_right hi, ite_eq_right hj]
  rcases le_or_gt (G.raw i j) U with hl | hl
  · refine (le_abs_self _).trans ((hc i hi j hj hb.1 hb.2).trans
      ((hs.short i j hl).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (G.base_le x i j)) he)))
    exact le_add_of_nonneg_right (by positivity)
  · have hh := P.long_pair G ε hx he hd (hs.long i j hl)
    rw [hx.fixed i hi, hx.fixed j hj] at hh
    exact (abs_sub_le_iff.mp hh).1

theorem reset [Fintype α] [Nonempty α] (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hd : P.DriftBound G ε) (hp : P.Endpoints ε)
    (hc : P.Contrast G b) (hs : P.Separation G ε b U) :
    ∃ c, P.Correct G ε c ∧ P.step G ε c = c ∧ ∀ y, P.step G ε y = y → y = c :=
  P.simultaneous G ε he (by linarith only [he'])
    (P.compatible G ε b U he he' hd hp hc hs)

end
end SFM.CenterUpdate.Snapshot
