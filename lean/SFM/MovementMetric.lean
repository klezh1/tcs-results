module

public import SFM.Movement
import Mathlib.Basic.Real.Pointwise

/-!
# Quadratic charges and the common motion bound

The Huber term controls signed contrasts using a collection of nearby
witnesses. Its linear term cancels in expectation. Together with the
fixed entropy records this gives an explicit transcript variable whose
mean is the drop in the full potential. We then separate the three kinds
of metric-edge estimates in the sampling argument.
-/

@[expose] public section

namespace SFM.Movement

open Finset Real Resample
open scoped Classical

noncomputable section

/-- Huber's derivative at x, clipped to the interval [-1,1]. -/
def slope (b x : ℝ) := if |x| ≤ b then x / b else if 0 ≤ x then 1 else -1

/-- Huber function in the normalization of the ordinary posterior potential. -/
def huber (b x : ℝ) := if |x| ≤ b then x ^ 2 / (2 * b) else |x| - b / 2

/-- New contrast y and old contrast x, in that order. -/
def excess (b y x : ℝ) := huber b y - huber b x - slope b x * (y - x)

variable {b x y t : ℝ}

theorem slope_le (hb : 0 < b) (x : ℝ) : |slope b x| ≤ 1 := by
  unfold slope
  split
  · next h => rw [abs_div, abs_of_pos hb]; exact (div_le_one hb).mpr h
  · split <;> simp

theorem huber_eq (hb : 0 < b) (x : ℝ) :
    huber b x = slope b x * x - b / 2 * slope b x ^ 2 := by
  by_cases h : |x| ≤ b
  · simp only [huber, slope, ite_eq_left h]
    field_simp
    ring
  · by_cases hx : 0 ≤ x
    · simp only [huber, slope, ite_eq_right h, ite_eq_left hx]
      rw [abs_of_nonneg hx]
      ring
    · simp only [huber, slope, ite_eq_right h, ite_eq_right hx]
      rw [abs_of_neg (lt_of_not_ge hx)]
      ring

theorem huber_ge (hb : 0 < b) (ht : |t| ≤ 1) (x : ℝ) :
    t * x - b / 2 * t ^ 2 ≤ huber b x := by
  unfold huber
  split
  · rw [le_div_iff₀ (by positivity : 0 < 2 * b)]
    nlinarith only [sq_nonneg (x - b * t)]
  · next hx =>
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx ⊢
      have h₁ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (lt_of_not_ge hx).le)
      nlinarith only [h₁, mul_nonneg hb.le (sq_nonneg (t - 1))]
    · rw [abs_of_nonpos h] at hx ⊢
      have h₁ := mul_nonneg (show 0 ≤ 1 + t by linarith)
        (sub_nonneg.mpr (lt_of_not_ge hx).le)
      nlinarith only [h₁, mul_nonneg hb.le (sq_nonneg (t + 1))]

theorem excess_nonneg (hb : 0 < b) (y x : ℝ) : 0 ≤ excess b y x := by
  rw [excess, huber_eq hb x]
  linarith only [huber_ge hb (slope_le hb x) y]

/-- At an interior old value, any common slope perturbation of size at
most one half provides a valid lower bound. -/
theorem excess_lower (hb : 0 < b) (hx : |x| ≤ b / 2) (ht : |t| ≤ 1 / 2) (y : ℝ) :
    t * (y - x) - b / 2 * t ^ 2 ≤ excess b y x := by
  have hsl : slope b x = x / b := by
    rw [slope, ite_eq_left (show |x| ≤ b by linarith)]
  have h : |slope b x| ≤ 1 / 2 := by
    rw [hsl, abs_div, abs_of_pos hb, div_le_iff₀ hb]
    linarith
  have hsum : |slope b x + t| ≤ 1 :=
    (abs_add_le _ _).trans (by linarith)
  have he : b * slope b x = x := by rw [hsl, mul_div_cancel₀ _ hb.ne']
  rw [excess, huber_eq hb x]
  linarith only [huber_ge hb hsum y, congrArg (· * t) he]

private theorem bound_from_slopes {D B : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (h : ∀ v : ℝ, |v| ≤ 1 / 2 → v * D - b * v ^ 2 ≤ B) :
    D ≤ 2 * √(b * B) + 4 * B := by
  by_cases hn : D ≤ 0
  · exact hn.trans (by positivity)
  by_cases hs : D ≤ b
  · have hv : |D / (2 * b)| ≤ 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg (le_of_not_ge hn) (by positivity)),
        div_le_iff₀ (by positivity : 0 < 2 * b)]
      linarith
    have ht := h _ hv
    have he : D / (2 * b) * D - b * (D / (2 * b)) ^ 2 = D ^ 2 / (4 * b) := by
      field_simp
      ring
    rw [he, div_le_iff₀ (by positivity : 0 < 4 * b)] at ht
    have hds : D ≤ 2 * √(b * B) := by
      nlinarith only [ht, sq_sqrt (mul_nonneg hb.le hB), sqrt_nonneg (b * B)]
    exact hds.trans (le_add_of_nonneg_right (by positivity))
  · have ht := h (1 / 2) (by norm_num)
    linarith [sqrt_nonneg (b * B)]

variable {ι : Type*} [Fintype ι]

/-- Total Huber divergence over all ordered pairs. -/
def toll (b : ℝ) (q p : ι → ℝ) :=
  ∑ i, ∑ j, excess b (q i - q j) (p i - p j)

theorem toll_nonneg (hb : 0 < b) (q p : ι → ℝ) : 0 ≤ toll b q p :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => excess_nonneg hb _ _))

/-- Witnesses near both old means can be used simultaneously. -/
def Witnesses (b : ℝ) (p : ι → ℝ) (i j : ι) (S : Finset ι) : Prop :=
  ∀ k ∈ S, |p i - p k| ≤ b / 2 ∧ |p j - p k| ≤ b / 2

theorem witness_charge (hb : 0 < b) (p q : ι → ℝ) {i j : ι} {S : Finset ι}
    (hw : Witnesses b p i j S) (ht : |t| ≤ 1 / 2) :
    (S.card : ℝ) * (t * ((q i - q j) - (p i - p j)) - b * t ^ 2) ≤ toll b q p := by
  by_cases hij : i = j
  · subst i
    simp only [sub_self, mul_zero, zero_sub]
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (neg_nonpos.mpr (mul_nonneg hb.le (sq_nonneg _)))).trans (toll_nonneg hb _ _)
  let c := fun a k => excess b (q a - q k) (p a - p k)
  have h₁ : ∑ k ∈ S, (c i k + c j k) ≤ ∑ k, (c i k + c j k) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      add_nonneg (excess_nonneg hb _ _) (excess_nonneg hb _ _))
  have h₂ : (∑ k, (c i k + c j k)) ≤ toll b q p := by
    have hl : (∑ a ∈ ({i, j} : Finset ι), ∑ k, c a k) ≤ toll b q p :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        sum_nonneg (fun _ _ => excess_nonneg hb _ _))
    rw [sum_insert (by simp [hij]), sum_singleton] at hl
    rw [sum_add_distrib]
    exact hl
  refine le_trans ?_ (h₁.trans h₂)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum (fun k hk => ?_)
  obtain ⟨hi, hj⟩ := hw k hk
  have hnt : |-t| ≤ 1 / 2 := by rwa [abs_neg]
  unfold c
  linarith only [excess_lower hb hi ht (q i - q k), excess_lower hb hj hnt (q j - q k)]

/-- Explicit dense-witness estimate, valid for an arbitrary real lower
bound m on the number of witnesses. -/
theorem dense_motion (hb : 0 < b) (p q : ι → ℝ) {i j : ι} {S : Finset ι}
    (hw : Witnesses b p i j S) {m D : ℝ} (hm : 0 < m) (hcard : m ≤ S.card)
    (hD : toll b q p ≤ D) :
    |(q i - q j) - (p i - p j)| ≤ 2 * √(b * (D / m)) + 4 * (D / m) := by
  have hB := div_nonneg ((toll_nonneg hb _ _).trans hD) hm.le
  have hf (v : ℝ) (hv : |v| ≤ 1 / 2) :
      v * ((q i - q j) - (p i - p j)) - b * v ^ 2 ≤ D / m := by
    rcases le_total (v * ((q i - q j) - (p i - p j)) - b * v ^ 2) 0 with h | h
    · exact h.trans hB
    · rw [le_div_iff₀ hm, mul_comm]
      exact (mul_le_mul_of_nonneg_right hcard h).trans ((witness_charge hb p q hw hv).trans hD)
  apply abs_le.mpr
  refine ⟨neg_le.mp (bound_from_slopes hb hB ?_), bound_from_slopes hb hB hf⟩
  intro v hv
  have hh := hf (-v) (by rwa [abs_neg])
  linarith

/-! ## Full one-step potential and cancellation of the linear terms -/

variable {Ω T L : Type*} [Fintype Ω] (μ : Law Ω) (τ : Ω → T) (X : ι → Ω → Bool)

/-- Simultaneous vector of ordinary bit means. -/
def means (w : Ω → ℝ) (i : ι) := bit (X i) w

/-- Sum of the Huber terms before division by n. -/
def huberSum (b : ℝ) (p : ι → ℝ) := ∑ i, ∑ j, huber b (p i - p j)

theorem avg_sum (f : Ω → ι → ℝ) :
    avg μ (fun a => ∑ i, f a i) = ∑ i, avg μ (fun a => f a i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_div (f : Ω → ℝ) (n : ℝ) :
    avg μ (fun a => f a / n) = avg μ f / n := by
  simp only [avg, ← mul_div_assoc, sum_div]

theorem avg_excess (b : ℝ) (f : Ω → ℝ) :
    avg μ (fun a => excess b (f a) (avg μ f)) =
      avg μ (fun a => huber b (f a)) - huber b (avg μ f) := by
  simp only [excess, avg_sub, avg_const, avg_scale, sub_self, mul_zero, sub_zero]

theorem avg_toll (b : ℝ) :
    avg μ (fun a => toll b (means X (kernel μ τ a)) (means X μ.p)) =
      avg μ (fun a => huberSum b (means X (kernel μ τ a))) - huberSum b (means X μ.p) := by
  have he (i j : ι) :
      avg μ (fun a => means X (kernel μ τ a) i - means X (kernel μ τ a) j) =
        means X μ.p i - means X μ.p j := by
    simp only [means, bit, avg_sub, avg_prob]
  simp only [toll, huberSum, avg_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simpa only [he] using avg_excess μ b
    (fun a => means X (kernel μ τ a) i - means X (kernel μ τ a) j)

variable {Z : L → Type*} [Fintype L] [∀ l, Fintype (Z l)] (R : Records Ω L Z)

/-- Full fixed-record potential. The normalization n is kept explicit to
allow auxiliary labels such as the two constant bits. -/
def energy (b n : ℝ) (w : Ω → ℝ) :=
  potential R w - huberSum b (means X w) / n

/-- All records contribute to the entropy charge. The other contribution
uses ordinary bit means even when some records include retention flags. -/
def charge (b n : ℝ) (a : Ω) :=
  spent μ τ R a + toll b (means X (kernel μ τ a)) (means X μ.p) / n

variable {n : ℝ}

theorem spent_le_charge (hb : 0 < b) (hn : 0 < n) (a : Ω) :
    spent μ τ R a ≤ charge μ τ X R b n a :=
  le_add_of_nonneg_right (div_nonneg (toll_nonneg hb _ _) hn.le)

theorem charge_nonneg (hb : 0 < b) (hn : 0 < n) (a : Ω) :
    0 ≤ charge μ τ X R b n a :=
  (spent_nonneg μ τ R a).trans (spent_le_charge μ τ X R hb hn a)

theorem toll_le_charge (b : ℝ) (hn : 0 < n) (a : Ω) :
    toll b (means X (kernel μ τ a)) (means X μ.p) ≤ n * charge μ τ X R b n a := by
  rw [mul_comm, ← div_le_iff₀ hn]
  exact le_add_of_nonneg_left (spent_nonneg μ τ R a)

theorem charge_fiber (b n : ℝ) {a c : Ω} (h : τ a = τ c) :
    charge μ τ X R b n a = charge μ τ X R b n c := by
  have he : means X (kernel μ τ a) = means X (kernel μ τ c) :=
    funext (fun _ => prob_fiber μ τ _ h)
  rw [charge, charge, he, spent_fiber μ τ R h]

/-- The mean of the common transcript charge is exactly the expected drop
in the full potential, with the records unchanged throughout the probe. -/
theorem mean_charge (b n : ℝ) :
    avg μ (charge μ τ X R b n) =
      energy X R b n μ.p - avg μ (fun a => energy X R b n (kernel μ τ a)) := by
  have he : avg μ (spent μ τ R) =
      potential R μ.p - avg μ (fun a => potential R (kernel μ τ a)) := mean_spent μ τ R
  unfold charge energy
  rw [avg_add, avg_div, avg_toll, he, avg_sub, avg_div]
  ring

theorem dense_charge (hb : 0 < b) (hn : 0 < n)
    {i j : ι} {S : Finset ι} (hw : Witnesses b (means X μ.p) i j S)
    {m : ℝ} (hm : 0 < m) (hcard : m ≤ S.card) (a : Ω) :
    |ordinary μ τ (X i) a - ordinary μ τ (X j) a| ≤
      2 * √(b * (n * charge μ τ X R b n a / m)) + 4 * (n * charge μ τ X R b n a / m) := by
  rw [show ordinary μ τ (X i) a - ordinary μ τ (X j) a =
    (means X (kernel μ τ a) i - means X (kernel μ τ a) j) - (means X μ.p i - means X μ.p j)
    by unfold means ordinary; ring]
  exact dense_motion hb _ _ hw hm hcard (toll_le_charge μ τ X R b hn a)

/-! ## Sampling metric estimates

The geometric argument supplies four nonnegative factors. On short edges
the retained distance is at most `short * D`. On other edges, `floor * D`
is at least one. These edges are either regular with ordinary disagreement
at most `regular * D`, or have many witnesses and `dense * D ≥ 1`.
The remaining two factors compare record scales to disagreement masses.
-/

structure Factors where
  short : ℝ
  floor : ℝ
  regular : ℝ
  dense : ℝ
  ordinaryScale : ℝ
  retainedScale : ℝ
  hs : 0 ≤ short
  hf : 0 ≤ floor
  hr : 0 ≤ regular
  hd : 0 ≤ dense
  ho : 0 ≤ ordinaryScale
  hg : 0 ≤ retainedScale

variable (G : Ω → Prop) (A : Factors) {m r : ℝ}

/-- One edge of length D. There is no density requirement in the first
two cases. -/
def Edge (b m : ℝ) (i j : ι) (D : ℝ) : Prop :=
  0 ≤ D ∧
    ((Covered μ R G (X i) (X j) A.retainedScale ∧
      gap G (X i) (X j) μ.p / prob μ.p G ≤ A.short * D) ∨
     (1 ≤ A.floor * D ∧
      ((Covered μ R (fun _ => True) (X i) (X j) A.ordinaryScale ∧
        gap (fun _ => True) (X i) (X j) μ.p ≤ A.regular * D) ∨
       (1 ≤ A.dense * D ∧ ∃ S, Witnesses b (means X μ.p) i j S ∧ m ≤ S.card))))

/-- A common price for all pairs, with J the full one-step charge and
e the loss due to conditioning. -/
def price (b n m J e : ℝ) :=
  2 * A.short * (rate (A.retainedScale * J) + 2 * e) +
    6 * A.floor * e + 2 * A.regular * rate (A.ordinaryScale * J) +
    A.dense * (2 * √(b * (n * J / m)) + 4 * (n * J / m))

theorem price_nonneg (b : ℝ) (hn : 0 < n) (hm : 0 < m)
    {J e : ℝ} (hJ : 0 ≤ J) (he : 0 ≤ e) : 0 ≤ price A b n m J e := by
  have ht := rate_nonneg (mul_nonneg A.hg hJ)
  have ho := rate_nonneg (mul_nonneg A.ho hJ)
  have hs := A.hs
  have hf := A.hf
  have hr := A.hr
  have hd := A.hd
  unfold price
  positivity

private theorem extend_edge {u v p q d e : ℝ} (hu : |u - p| ≤ 3 * e)
    (hv : |v - q| ≤ 3 * e) (hp : |p - q| ≤ d) :
    |u - v| ≤ 6 * e + d := by
  rw [abs_sub_comm v q] at hv
  exact (abs_sub_le u p v).trans (by linarith only [hu, hv, hp, abs_sub_le p q v])

/-- All edges satisfying the three geometric alternatives are controlled
simultaneously, with no maximum taken over independent cost variables. -/
theorem edge_motion (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r)
    {a : Ω} (ha : 0 < μ.p a) {i j : ι} {D : ℝ} (hedge : Edge μ X R G A b m i j D) :
    |delta μ τ G (X i) a - delta μ τ G (X j) a| ≤
      price A b n m (charge μ τ X R b n a) (noise μ τ G r a) * D := by
  let J := charge μ τ X R b n a
  let e := noise μ τ G r a
  have hj : 0 ≤ J := charge_nonneg μ τ X R hb hn a
  have he : 0 ≤ e := noise_nonneg μ τ G hr ha
  have hret := rate_nonneg (mul_nonneg A.hg hj)
  have hord := rate_nonneg (mul_nonneg A.ho hj)
  have hd := div_nonneg (mul_nonneg hn.le hj) hm.le
  obtain ⟨hD, hc⟩ := hedge
  let s := 2 * A.short * (rate (A.retainedScale * J) + 2 * e)
  let f := 6 * A.floor * e
  let o := 2 * A.regular * rate (A.ordinaryScale * J)
  let w := A.dense * (2 * √(b * (n * J / m)) + 4 * (n * J / m))
  have hs : 0 ≤ s := mul_nonneg (mul_nonneg (by norm_num) A.hs)
    (add_nonneg hret (mul_nonneg (by norm_num) he))
  have hf : 0 ≤ f := mul_nonneg (mul_nonneg (by norm_num) A.hf) he
  have ho : 0 ≤ o := mul_nonneg (mul_nonneg (by norm_num) A.hr) hord
  have hw : 0 ≤ w := mul_nonneg A.hd (by positivity)
  change _ ≤ (s + f + o + w) * D
  have hpaid := spent_le_charge μ τ X R hb hn a
  rcases hc with ⟨hcov, hgap⟩ | ⟨hfloor, hc⟩
  · refine (delta_motion μ τ R G (X i) (X j) ha hpaid A.hg hcov hz hr).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show s ≤ s + f + o + w by linarith) hD)
    have hm' : 0 ≤ 2 * (rate (A.retainedScale * J) + 2 * e) := by positivity
    refine (mul_le_mul_of_nonneg_left hgap hm').trans_eq ?_
    unfold s
    ring
  have hnoise : 6 * e ≤ f * D := by
    have ht := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ 6 * e by positivity)
    unfold f
    linarith only [ht]
  have hp : |ordinary μ τ (X i) a - ordinary μ τ (X j) a| ≤ (o + w) * D := by
    rcases hc with ⟨hcov, hgap⟩ | ⟨hdeep, S, hS, hcard⟩
    · refine (ordinary_motion μ τ R (X i) (X j) hpaid hcov).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hw) hD)
      have ht := mul_le_mul_of_nonneg_right hgap hord
      unfold o
      linarith only [ht]
    · refine (dense_charge μ τ X R hb hn hS hm hcard a).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ho) hD)
      have ht := mul_le_mul_of_nonneg_left hdeep
        (show 0 ≤ 2 * √(b * (n * J / m)) + 4 * (n * J / m) by positivity)
      unfold w
      linarith only [ht]
  refine (extend_edge (delta_error μ τ G (X i) hz hr ha)
    (delta_error μ τ G (X j) hz hr ha) hp).trans ?_
  change 6 * e + (o + w) * D ≤ _
  linarith only [hnoise, mul_nonneg hs hD]

/-! ## Expected cost of the common multiplier -/

section
omit [Fintype ι] [Fintype L] [∀ l, Fintype (Z l)]

theorem avg_sqrt (f : Ω → ℝ) (hf : ∀ a, 0 ≤ f a) :
    avg μ (fun a => √(f a)) ≤ √(avg μ f) := by
  have hc := avg_sqrt_event μ f hf (fun _ => True)
  simpa only [prob, flag, ite_true, mul_one, μ.total, sqrt_one] using hc

theorem avg_price (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (J e : Ω → ℝ) (hj : ∀ a, 0 ≤ J a) :
    avg μ (fun a => price A b n m (J a) (e a)) ≤ price A b n m (avg μ J) (avg μ e) := by
  have hf := avg_rate μ (fun a => A.retainedScale * J a) (fun a => mul_nonneg A.hg (hj a))
  have ho := avg_rate μ (fun a => A.ordinaryScale * J a) (fun a => mul_nonneg A.ho (hj a))
  have hd := avg_sqrt μ (fun a => b * (n * J a / m))
    (fun a => mul_nonneg hb.le (div_nonneg (mul_nonneg hn.le (hj a)) hm.le))
  rw [avg_scale] at hf ho
  rw [avg_scale, avg_div, avg_scale] at hd
  simp only [price, avg_add, avg_scale, avg_div]
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) ?_
  · exact mul_le_mul_of_nonneg_left (add_le_add_left hf _) (mul_nonneg (by norm_num) A.hs)
  · exact mul_le_mul_of_nonneg_left ho (mul_nonneg (by norm_num) A.hr)
  · exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hd (by norm_num)) _) A.hd

theorem rate_mono {u v : ℝ} (h : u ≤ v) : rate u ≤ rate v :=
  add_le_add h (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (by norm_num))

theorem price_mono (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    {J J' e e' : ℝ} (hj : J ≤ J') (he : e ≤ e') :
    price A b n m J e ≤ price A b n m J' e' := by
  have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj hn.le) hm.le
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_left
      (add_le_add (rate_mono (mul_le_mul_of_nonneg_left hj A.hg))
        (mul_le_mul_of_nonneg_left he (by norm_num))) (mul_nonneg (by norm_num) A.hs)
  · exact mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) A.hf)
  · exact mul_le_mul_of_nonneg_left (rate_mono (mul_le_mul_of_nonneg_left hj A.ho))
      (mul_nonneg (by norm_num) A.hr)
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hb.le)) (by norm_num))
      (mul_le_mul_of_nonneg_left hd (by norm_num))) A.hd

end

/-- The ordinary-law expectation of the multiplier is controlled by the
expected drop in the fixed-record potential and the rejection cap. -/
theorem mean_price (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (hr : 1 - prob μ.p G ≤ r) {B : ℝ}
    (hB : energy X R b n μ.p - avg μ (fun a => energy X R b n (kernel μ τ a)) ≤ B) :
    avg μ (fun a => price A b n m (charge μ τ X R b n a) (noise μ τ G r a)) ≤
      price A b n m B (2 * r) := by
  rw [← mean_charge μ τ X R b n] at hB
  exact (avg_price μ A hb hn hm _ _ (charge_nonneg μ τ X R hb hn)).trans
    (price_mono A hb hn hm hB (mean_noise μ τ G hr))

/-- The bound holds for every eligible edge of any length on the same
positive transcript, including an edge picked after observing that transcript. -/
theorem common_motion (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r) {B : ℝ}
    (hB : energy X R b n μ.p - avg μ (fun a => energy X R b n (kernel μ τ a)) ≤ B) :
    ∃ K : Ω → ℝ, avg μ K ≤ price A b n m B (2 * r) ∧
      (∀ a c, τ a = τ c → K a = K c) ∧
      ∀ a, 0 < μ.p a → 0 ≤ K a ∧ ∀ (i j : ι) (D : ℝ), Edge μ X R G A b m i j D →
        |delta μ τ G (X i) a - delta μ τ G (X j) a| ≤ K a * D := by
  refine ⟨_, mean_price μ τ X R G A hb hn hm hr hB, ?_, ?_⟩
  · intro a c h
    simp only [charge_fiber μ τ X R b n h, noise, prob_fiber μ τ G h]
  · intro a ha
    exact ⟨price_nonneg A b hn hm (charge_nonneg μ τ X R hb hn a)
      (noise_nonneg μ τ G hr ha), fun _ _ _ h => edge_motion μ τ X R G A hb hn hm hz hr ha h⟩

/-! ## Passing to shortest paths and the balancing dummy -/

/-- A weighted graph can have several edges between the same vertices. -/
inductive Path {V : Type*} (arc : V → V → ℝ → Prop) : V → V → ℝ → Prop
  | stay (i : V) : Path arc i i 0
  | step {i j k : V} {u v : ℝ} (h : arc i j u) (p : Path arc j k v) :
      Path arc i k (u + v)

variable {V : Type*}

def distance (arc : V → V → ℝ → Prop) (i j : V) :=
  sInf {d | Path arc i j d}

/-- Least nonnegative simultaneous slope, used when a finite bound exists. -/
def lip (D : V → V → ℝ) (f : V → ℝ) :=
  sInf {K : ℝ | 0 ≤ K ∧ ∀ i j, |f i - f j| ≤ K * D i j}

section
omit [Fintype ι] [Fintype L] [∀ l, Fintype (Z l)]

theorem path_bound {arc : V → V → ℝ → Prop} {K : ℝ} (f : V → ℝ)
    (hf : ∀ i j d, arc i j d → |f i - f j| ≤ K * d) {i j : V} {d : ℝ}
    (h : Path arc i j d) : |f i - f j| ≤ K * d := by
  induction h with
  | stay i => simp
  | @step i j k u v h _ ih =>
    rw [mul_add]
    exact (abs_sub_le _ (f j) _).trans (add_le_add (hf i j u h) ih)

theorem lip_le {arc : V → V → ℝ → Prop} {K : ℝ} (hK : 0 ≤ K) (f : V → ℝ)
    (hc : ∀ i j, ∃ d, Path arc i j d)
    (hf : ∀ i j d, arc i j d → |f i - f j| ≤ K * d) :
    lip (distance arc) f ≤ K := by
  apply csInf_le
  · exact ⟨0, fun _ h => h.1⟩
  refine ⟨hK, fun i j => ?_⟩
  rcases hK.eq_or_lt with h | h
  · obtain ⟨d, hd⟩ := hc i j
    simpa only [← h, zero_mul] using path_bound f hf hd
  rw [mul_comm, ← div_le_iff₀ h]
  apply le_csInf (s := {d | Path arc i j d}) (hc i j)
  intro d hd
  rw [div_le_iff₀ h, mul_comm]
  exact path_bound f hf hd

/-- Constant bits, including the balancing dummy, have displacement zero.
Either fixed bit can therefore stand in for the dummy on a chosen edge. -/
theorem constant_delta (hz : 0 < prob μ.p G) (c : Bool) (a : Ω) :
    delta μ τ G (fun _ => c) a = 0 := by
  rcases (prob_nonneg (kernel_nonneg μ τ a) G).eq_or_lt with he | hp
  · exact delta_null μ τ G _ he.symm
  cases c
  · simp [delta, center, ones, prob, flag]
  · simp only [delta, center, ones, and_true, div_self hp.ne', div_self hz.ne', sub_self, mul_zero]

/-- Each vertex may use its own label or either constant label on an edge
where both bits in the substitution are constant. -/
def SameBitMotion (U W : Ω → Bool) : Prop :=
  U = W ∨ (∃ c, U = fun _ => c) ∧ (∃ c, W = fun _ => c)

theorem same_delta {U W : Ω → Bool} (hz : 0 < prob μ.p G) (h : SameBitMotion U W) (a : Ω) :
    delta μ τ G U a = delta μ τ G W a := by
  rcases h with rfl | ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
  · rfl
  · rw [constant_delta μ τ G hz, constant_delta μ τ G hz]

end

/-- Expected Lipschitz motion under the ordinary law. The premises isolate
the geometric edge checks and the input bound B on the expected potential
drop. The proof pays for the entire metric on each transcript at once. -/
theorem expected_lipschitz (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r) {B : ℝ}
    (hB : energy X R b n μ.p - avg μ (fun a => energy X R b n (kernel μ τ a)) ≤ B)
    (U : V → Ω → Bool) (arc : V → V → ℝ → Prop) (hc : ∀ i j, ∃ d, Path arc i j d)
    (hedge : ∀ i j d, arc i j d → ∃ x y, SameBitMotion (U i) (X x) ∧
      SameBitMotion (U j) (X y) ∧ Edge μ X R G A b m x y d) :
    avg μ (fun a => lip (distance arc) (fun i => delta μ τ G (U i) a)) ≤
      price A b n m B (2 * r) := by
  obtain ⟨K, hk, _, h⟩ := common_motion μ τ X R G A hb hn hm hz hr hB
  refine (avg_mono μ (g := K) ?_).trans hk
  intro a ha
  apply lip_le (h a ha).1 _ hc
  intro i j d hd
  obtain ⟨x, y, hx, hy, he⟩ := hedge i j d hd
  have hz' : 0 < prob μ.p G := by linarith
  rw [same_delta μ τ G hz' hx a, same_delta μ τ G hz' hy a]
  exact (h a ha).2 x y d he

section
omit [Fintype ι] [Fintype L] [∀ l, Fintype (Z l)]
open scoped Pointwise

/-- Scaling a field scales its least valid nonnegative Lipschitz bound. -/
theorem lip_scale (D : V → V → ℝ) (f : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    lip D (fun i => c * f i) = c * lip D f := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    rw [zero_mul]
    have hz : (0 : ℝ) ∈ {K : ℝ | 0 ≤ K ∧
        ∀ i j, |0 * f i - 0 * f j| ≤ K * D i j} := by simp
    exact le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hz)
      (le_csInf ⟨0, hz⟩ (fun _ h => h.1))
  have hs : {K : ℝ | 0 ≤ K ∧ ∀ i j, |c * f i - c * f j| ≤ K * D i j} =
      c • {K : ℝ | 0 ≤ K ∧ ∀ i j, |f i - f j| ≤ K * D i j} := by
    ext K
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨hk, h⟩
      refine ⟨K / c, ⟨div_nonneg hk hc, fun i j => ?_⟩, mul_div_cancel₀ K hp.ne'⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
      simpa only [← mul_sub, abs_mul, abs_of_pos hp] using h i j
    · rintro ⟨k, ⟨hk, h⟩, rfl⟩
      refine ⟨mul_nonneg hc hk, fun i j => ?_⟩
      rw [← mul_sub, abs_mul, abs_of_pos hp, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h i j) hc
  unfold lip
  rw [hs, Real.sInf_smul_of_nonneg hc, smul_eq_mul]

/-- The change of law is applied to a transcript statistic. The sampled
price itself need not be transcript-measurable. -/
theorem retained_lip_eq (U : V → Ω → Bool) (D : V → V → ℝ) :
    retained μ G (fun a => lip D (fun i =>
      center G (U i) (kernel μ τ a) - center G (U i) μ.p)) =
    avg μ (fun a => lip D (fun i => delta μ τ G (U i) a)) := by
  rw [likelihood_identity μ τ G _ (by
    intro a c h
    simp only [center, ones, prob_fiber μ τ _ h])]
  unfold delta
  simp_rw [fun a => lip_scale D (fun i =>
    center G (U i) (kernel μ τ a) - center G (U i) μ.p) (likelihood_nonneg μ τ G a)]

end

end

end SFM.Movement
