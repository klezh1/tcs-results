module

public import SFM.RecordBudget
public import SFM.MovementMetric

/-!
# Scalar posterior costs on disjoint stopped intervals

The slope at a start is determined by that transcript. Removing its
mean-zero contribution leaves the change of the scalar potential. We
can split that change along the path and restore the one-step slopes,
because an interval's activity is known before the step. Thus intervals
may depend on the input through any observed history, and may overlap
at their endpoints. The same argument pays for squared mean movements
and for all the ordered pairs of a Huber charge.
-/

@[expose] public section

namespace SFM.StoppedHuber

open Finset Resample Movement Information
open scoped Classical

noncomputable section

variable {Ω T T' ι L : Type*} [Fintype Ω]

/-- The new value is the first of the two scalar arguments. The slope
can be any choice of supporting slope. -/
def error (φ dφ : ℝ → ℝ) (y x : ℝ) := φ y - φ x - dφ x * (y - x)

variable (μ : Law Ω)

private theorem pull (t : Ω → T) (A X : Ω → ℝ)
    (ha : ∀ a b, t a = t b → A a = A b) :
    avg μ (fun a => A a * posterior μ t X a) = avg μ (fun a => A a * X a) := by
  have h := condition μ t (fun a b => A a * X b)
    (fun a b he => by rw [ha a b he])
  simp only [mul_left_comm (kernel μ t _ _) (A _), ← mul_sum] at h
  exact h.symm

/-- The slope contribution vanishes even with any predictable multiplier. -/
theorem weighted (t : Ω → T) (u : Ω → T') (X : Ω → ℝ) (φ dφ : ℝ → ℝ)
    (href : ∀ a b, u a = u b → t a = t b)
    (A : Ω → ℝ) (ha : ∀ a b, t a = t b → A a = A b) :
    avg μ (fun a => A a * error φ dφ (posterior μ u X a) (posterior μ t X a)) =
      avg μ (fun a => A a * (φ (posterior μ u X a) - φ (posterior μ t X a))) := by
  let B := fun a => A a * dφ (posterior μ t X a)
  have hb (a b : Ω) (he : t a = t b) : B a = B b := by
    simp only [B, ha a b he, posterior, fiber_eq μ t he]
  simp only [error, mul_sub, ← mul_assoc, avg_sub]
  rw [pull μ u B X (fun a b he => hb a b (href a b he)), pull μ t B X hb,
    sub_self, sub_zero]

theorem mean_error (t : Ω → T) (u : Ω → T') (X : Ω → ℝ) (φ dφ : ℝ → ℝ)
    (href : ∀ a b, u a = u b → t a = t b) :
    avg μ (fun a => error φ dφ (posterior μ u X a) (posterior μ t X a)) =
      avg μ (fun a => φ (posterior μ u X a)) - avg μ (fun a => φ (posterior μ t X a)) := by
  simpa only [one_mul, avg_sub] using weighted μ t u X φ dφ href (fun _ => 1) (by simp)

theorem abs_mean (t : Ω → T) (X : Ω → ℝ) (hX : ∀ a, |X a| ≤ 1)
    {a : Ω} (ha : 0 < μ.p a) : |posterior μ t X a| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum ?_).trans_eq (kernel_total μ t ha)
  intro b _
  rw [abs_mul, abs_of_nonneg (kernel_nonneg μ t a b)]
  exact mul_le_of_le_one_right (kernel_nonneg μ t a b) (hX b)

variable (H : Ticks.History Ω T)

/-- Scalar tangent errors split in expectation over the active transitions. -/
theorem split_interval (u v : Stop H) (N : ℕ) (X : Ω → ℝ) (φ dφ : ℝ → ℝ)
    (hu : ∀ a, u.time a ≤ v.time a) (hv : ∀ a, v.time a ≤ N) :
    avg H.μ (fun a => error φ dφ (posterior H.μ v.view X a) (posterior H.μ u.view X a)) =
      ∑ t ∈ range N, avg H.μ (fun a => flag (u.active v t) a *
        error φ dφ (posterior H.μ (H.info (t+1)) X a) (posterior H.μ (H.info t) X a)) := by
  rw [mean_error _ _ _ _ _ _ (u.refine v hu), ← avg_sub]
  have h (a : Ω) : φ (posterior H.μ v.view X a) - φ (posterior H.μ u.view X a) =
      ∑ t ∈ range N, flag (u.active v t) a *
        (φ (posterior H.μ (H.info (t+1)) X a) - φ (posterior H.μ (H.info t) X a)) := by
    simp only [posterior, v.row, u.row]
    exact u.difference v N a (fun t => φ (posterior H.μ (H.info t) X a)) (hu a) (hv a)
  simp only [h, avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ =>
    (weighted H.μ _ _ X φ dφ (H.refines t) (flag (u.active v t))
      (fun a b he => by simp only [flag, u.active_eq v t he])).symm

theorem accumulated (N : ℕ) (X : Ω → ℝ) (φ dφ : ℝ → ℝ) :
    ∑ t ∈ range N, avg H.μ (fun a =>
      error φ dφ (posterior H.μ (H.info (t+1)) X a) (posterior H.μ (H.info t) X a)) =
    avg H.μ (fun a => φ (posterior H.μ (H.info N) X a)) -
      avg H.μ (fun a => φ (posterior H.μ (H.info 0) X a)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, mean_error _ _ _ _ _ _ (H.refines n)]
    ring

variable [Fintype ι] (u v : ι → Stop H)

private theorem cover_le (hd : Separate H u v) (t : ℕ) (a : Ω) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i, flag ((u i).active (v i) t) a * x ≤ x := by
  by_cases h : ∃ i, (u i).active (v i) t a
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [flag, ite_eq_left hi, one_mul]
    intro j _ hji
    have hj : ¬ (u j).active (v j) t a := fun hj => hji (hd t a j i hj hi)
    simp [flag, hj]
  · push Not at h
    simpa [flag, h] using hx

/-- Any bounded scalar potential with supporting slopes on the range
of the posterior pays for the disjoint intervals. They need not be
ordered by their indices. -/
theorem disjoint_scalar (N : ℕ) (X : Ω → ℝ) (φ dφ : ℝ → ℝ) {l r : ℝ}
    (hφ : ∀ x, |x| ≤ 1 → l ≤ φ x ∧ φ x ≤ r)
    (hs : ∀ y x, |y| ≤ 1 → |x| ≤ 1 → 0 ≤ error φ dφ y x)
    (hX : ∀ a, |X a| ≤ 1)
    (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hd : Separate H u v) :
    ∑ i, avg H.μ (fun a =>
      error φ dφ (posterior H.μ (v i).view X a) (posterior H.μ (u i).view X a)) ≤
      r - l := by
  calc
    _ ≤ ∑ t ∈ range N, avg H.μ (fun a =>
        error φ dφ (posterior H.μ (H.info (t+1)) X a) (posterior H.μ (H.info t) X a)) := by
      simp_rw [split_interval H _ _ N X φ dφ (hu _) (hv _)]
      rw [sum_comm]
      refine sum_le_sum fun t _ => ?_
      rw [← avg_sum]
      exact avg_mono H.μ fun a ha => cover_le H u v hd t a
        (hs _ _ (abs_mean H.μ _ X hX ha) (abs_mean H.μ _ X hX ha))
    _ ≤ _ := by
      rw [accumulated]
      refine sub_le_sub ?_ ?_
      · rw [← avg_const H.μ r]
        exact avg_mono H.μ fun a ha => (hφ _ (abs_mean H.μ _ X hX ha)).2
      · rw [← avg_const H.μ l]
        exact avg_mono H.μ fun a ha => (hφ _ (abs_mean H.μ _ X hX ha)).1

theorem huber_range {b : ℝ} (hb : 0 < b) (x : ℝ) (hx : |x| ≤ 1) :
    0 ≤ huber b x ∧ huber b x ≤ 1 := by
  constructor
  · simpa using huber_ge hb (t := 0) (by simp) x
  rw [huber_eq hb x]
  refine (sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))).trans ?_
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (slope_le hb x))

/-- Unit cost per ordered pair of labels, with its own interval choices. -/
theorem disjoint_huber (N : ℕ) (X : Ω → ℝ) {b : ℝ} (hb : 0 < b)
    (hX : ∀ a, |X a| ≤ 1)
    (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hd : Separate H u v) :
    ∑ i, avg H.μ (fun a =>
      excess b (posterior H.μ (v i).view X a) (posterior H.μ (u i).view X a)) ≤ 1 := by
  exact (disjoint_scalar H u v N X (huber b) (slope b) (huber_range hb)
    (fun y x _ _ => excess_nonneg hb y x) hX hu hv hd).trans_eq (sub_zero _)

/-- Squared changes of posterior means cost at most one per label. -/
theorem disjoint_square (N : ℕ) (X : Ω → ℝ) (hX : ∀ a, |X a| ≤ 1)
    (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hd : Separate H u v) :
    ∑ i, avg H.μ (fun a =>
      (posterior H.μ (v i).view X a - posterior H.μ (u i).view X a) ^ 2) ≤ 1 := by
  have he (y x : ℝ) : error (fun z => z ^ 2) (fun z => 2 * z) y x = (y - x) ^ 2 := by
    unfold error
    ring
  have hr (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  simpa only [he, sub_zero] using disjoint_scalar H u v N X (fun z => z ^ 2)
    (fun z => 2 * z) hr (fun y x _ _ => by rw [he]; exact sq_nonneg _) hX hu hv hd

/-- An ordered pair can be tested on a calendar particular to that pair. -/
theorem disjoint_pair (N : ℕ) (X Y : Ω → Bool) {b : ℝ} (hb : 0 < b)
    (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hd : Separate H u v) :
    ∑ i, avg H.μ (fun a => excess b
      (bit X (kernel H.μ (v i).view a) - bit Y (kernel H.μ (v i).view a))
      (bit X (kernel H.μ (u i).view a) - bit Y (kernel H.μ (u i).view a))) ≤ 1 := by
  let Z := fun a => flag (fun c => X c = true) a - flag (fun c => Y c = true) a
  have hZ (a : Ω) : |Z a| ≤ 1 := by
    cases hx : X a <;> cases hy : Y a <;> simp [Z, flag, hx, hy]
  simpa only [posterior, Z, bit, prob, mul_sub, sum_sub_distrib] using
    disjoint_huber H u v N Z hb hZ hu hv hd

/-- The total Huber cost on common intervals, before division by the
normalizing size. The label type may include the fixed endpoints. -/
theorem disjoint_toll [Fintype L] (N : ℕ) (X : L → Ω → Bool) {b : ℝ} (hb : 0 < b)
    (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hd : Separate H u v) :
    ∑ i, avg H.μ (fun a => toll b (means X (kernel H.μ (v i).view a))
        (means X (kernel H.μ (u i).view a))) ≤ (Fintype.card L : ℝ) ^ 2 := by
  simp only [toll, avg_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x : L, ∑ _y : L, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun y _ => disjoint_pair H u v N (X x) (X y) hb hu hv hd
    _ = _ := by simp [sq]

end
end SFM.StoppedHuber
