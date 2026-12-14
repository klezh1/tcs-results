module

public import SFM.Resample
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous posterior movement

We work on one finite probability space at the start of an observation.
The hidden record and the retained event are held fixed. The transcript
can include the whole path to a bounded stopping time. A record event is
controlled by the squared distance of the square roots of its two laws.
This gives the relative movement estimate directly, without dividing by
an oriented mismatch probability or using a binary KL approximation.
-/

@[expose] public section

namespace SFM.Movement

open Finset Real Resample
open scoped Classical

noncomputable section

variable {Ω T Y L : Type*} [Fintype Ω]

/-- Indicator with real values. -/
def flag (E : Ω → Prop) (a : Ω) : ℝ := if E a then 1 else 0

/-- Event probability, also defined for the zero posterior on a null fiber. -/
def prob (w : Ω → ℝ) (E : Ω → Prop) := ∑ a, w a * flag E a

theorem prob_nonneg {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (E : Ω → Prop) :
    0 ≤ prob w E := by
  exact sum_nonneg (fun a _ => mul_nonneg (hw a) (by unfold flag; split <;> simp))

theorem prob_mono {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a)
    {E F : Ω → Prop} (h : ∀ a, E a → F a) : prob w E ≤ prob w F := by
  refine sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left ?_ (hw a))
  by_cases ha : E a
  · simp [flag, ha, h a ha]
  · simp only [flag, ite_eq_right ha]
    split <;> simp

theorem prob_le_one {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (E : Ω → Prop) : prob w E ≤ 1 :=
  (sum_le_sum (fun a _ => mul_le_of_le_one_right (hw a)
    (show flag E a ≤ 1 by unfold flag; split <;> simp))).trans_eq ht

variable (μ : Law Ω) (τ : Ω → T)

theorem mean_prob (E : Ω → Prop) :
    ∑ a, μ.p a * prob (kernel μ τ a) E = prob μ.p E :=
  mean_posterior μ τ (flag E)

theorem prob_fiber (E : Ω → Prop) {a b : Ω} (h : τ a = τ b) :
    prob (kernel μ τ a) E = prob (kernel μ τ b) E := by
  change posterior μ τ (flag E) a = posterior μ τ (flag E) b
  simp only [posterior_eq, mass, h]

/-- Absolute continuity on every fiber, including fibers of mass zero. -/
theorem prob_zero {E : Ω → Prop} (he : prob μ.p E = 0) (a : Ω) :
    prob (kernel μ τ a) E = 0 := by
  have h (b : Ω) : μ.p b * flag E b = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun c _ => mul_nonneg (μ.nonneg c)
      (show 0 ≤ flag E c by unfold flag; split <;> simp))).mp he b (mem_univ _)
  change posterior μ τ (flag E) a = 0
  rw [posterior_eq, sum_eq_zero (fun b _ => h b), zero_div]

/-! ## The entropy charge of one observation -/

/-- A scalar relative entropy term with the linear part subtracted.
On normalized distributions these linear parts cancel. -/
def divergence (p q : ℝ) : ℝ := q * log q - q * log p - q + p

/-- Squared Hellinger distance is paid for by relative entropy. -/
theorem hellinger_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : p = 0 → q = 0) :
    (√q - √p) ^ 2 ≤ divergence p q := by
  rcases hq.eq_or_lt with h | h
  · subst q
    simp [divergence, sq_sqrt hp]
  have hpos := lt_of_le_of_ne hp (fun e => h.ne (hac e.symm).symm)
  have hs := Real.sqrt_pos_of_pos h
  have ht := Real.sqrt_pos_of_pos hpos
  have hi := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne', log_sqrt hp, log_sqrt hq, le_sub_iff_add_le] at hi
  have hj := mul_le_mul_of_nonneg_right hi hs.le
  rw [div_mul_cancel₀ _ hs.ne'] at hj
  have hk := mul_le_mul_of_nonneg_right hj hs.le
  rw [mul_assoc, ← sq, sq_sqrt hq] at hk
  unfold divergence
  nlinarith only [hk, sq_sqrt hp, sq_sqrt hq]

/-- A common error multiplier for a cost I per unit of old total disagreement. -/
def rate (I : ℝ) : ℝ := I + 2 * √I

theorem rate_nonneg {I : ℝ} (hI : 0 ≤ I) : 0 ≤ rate I :=
  add_nonneg hI (mul_nonneg (by norm_num) (sqrt_nonneg _))

/-- The event can be much smaller than g. No lower bound on its old mass
is needed. -/
theorem event_bound [Fintype Y] (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hac : ∀ y, p y = 0 → q y = 0) (s : Finset Y) {g I : ℝ}
    (hs : ∑ y ∈ s, p y ≤ g)
    (hcost : ∑ y, divergence (p y) (q y) ≤ g * I) :
    |(∑ y ∈ s, q y) - ∑ y ∈ s, p y| ≤ g * rate I := by
  let v := fun y => √(q y) - √(p y)
  have h₁ : ∑ y ∈ s, v y ^ 2 ≤ g * I := by
    refine le_trans ?_ hcost
    refine (sum_le_sum (fun y _ => hellinger_le (hp y) (hq y) (hac y))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ =>
      (sq_nonneg _).trans (hellinger_le (hp y) (hq y) (hac y)))
  have hg := (sum_nonneg (fun y _ => hp y)).trans hs
  have h₂ : |∑ y ∈ s, √(p y) * v y| ≤ g * √I := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun y => √(p y)) (fun y => |v y|)).trans ?_
    simp only [sq_sqrt (hp _), sq_abs]
    calc
      _ ≤ √g * √(g * I) := mul_le_mul (sqrt_le_sqrt hs) (sqrt_le_sqrt h₁)
        (sqrt_nonneg _) (sqrt_nonneg _)
      _ = _ := by rw [sqrt_mul hg, ← mul_assoc, ← sq, sq_sqrt hg]
  have he (y : Y) : q y - p y = v y ^ 2 + 2 * (√(p y) * v y) := by
    unfold v
    nlinarith only [sq_sqrt (hp y), sq_sqrt (hq y)]
  rw [← sum_sub_distrib]
  simp_rw [he, sum_add_distrib, ← mul_sum]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sum_nonneg (fun y _ => sq_nonneg (v y))), abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  unfold rate
  linarith only [h₁, h₂]

/-- Distribution of an arbitrary finite record r. -/
def lawOf (r : Ω → Y) (w : Ω → ℝ) (y : Y) : ℝ := prob w (fun a => r a = y)

theorem law_event (r : Ω → Y) (w : Ω → ℝ) (s : Finset Y) (E : Ω → Prop)
    (he : ∀ a, E a ↔ r a ∈ s) : ∑ y ∈ s, lawOf r w y = prob w E := by
  unfold lawOf prob
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [flag, he a]

theorem law_total [Fintype Y] (r : Ω → Y) (w : Ω → ℝ) :
    ∑ y, lawOf r w y = ∑ a, w a := by
  rw [law_event r w univ (fun _ => True) (by simp)]
  simp [prob, flag]

/-- Entropy of r under the specified input weights, in natural units. -/
def entropy [Fintype Y] (r : Ω → Y) (w : Ω → ℝ) :=
  -∑ y, lawOf r w y * log (lawOf r w y)

/-- Nonnegative entropy charge on each transcript. -/
def cost [Fintype Y] (r : Ω → Y) (a : Ω) : ℝ :=
  ∑ y, divergence (lawOf r μ.p y) (lawOf r (kernel μ τ a) y)

theorem cost_nonneg [Fintype Y] (r : Ω → Y) (a : Ω) : 0 ≤ cost μ τ r a := by
  refine sum_nonneg (fun y _ => ?_)
  exact (sq_nonneg _).trans (hellinger_le (prob_nonneg μ.nonneg _)
    (prob_nonneg (kernel_nonneg μ τ a) _) (fun he => prob_zero μ τ he a))

theorem cost_fiber [Fintype Y] (r : Ω → Y) {a b : Ω} (h : τ a = τ b) :
    cost μ τ r a = cost μ τ r b := by
  simp only [cost, lawOf, prob_fiber μ τ _ h]

/-- On each positive state, the charge equals relative entropy with the
posterior as first argument. -/
theorem cost_eq_kl [Fintype Y] (r : Ω → Y) {a : Ω} (ha : 0 < μ.p a) :
    cost μ τ r a = ∑ y, lawOf r (kernel μ τ a) y *
      (log (lawOf r (kernel μ τ a) y) - log (lawOf r μ.p y)) := by
  simp only [cost, divergence, mul_sub, sum_add_distrib, sum_sub_distrib, law_total,
    kernel_total μ τ ha, μ.total, sub_add_cancel]

theorem mean_cost [Fintype Y] (r : Ω → Y) :
    ∑ a, μ.p a * cost μ τ r a =
      entropy r μ.p - ∑ a, μ.p a * entropy r (kernel μ τ a) := by
  have he (y : Y) : ∑ a, μ.p a * divergence (lawOf r μ.p y)
      (lawOf r (kernel μ τ a) y) =
      (∑ a, μ.p a * (lawOf r (kernel μ τ a) y * log (lawOf r (kernel μ τ a) y))) -
        lawOf r μ.p y * log (lawOf r μ.p y) := by
    have hp : ∑ a, μ.p a * lawOf r (kernel μ τ a) y = lawOf r μ.p y := mean_prob μ τ _
    simp only [divergence, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    simp_rw [← mul_assoc, ← sum_mul, hp, μ.total, one_mul]
    ring
  simp only [cost, entropy, mul_neg, sum_neg_distrib, mul_sum]
  rw [sum_comm, sum_comm (f := fun a y =>
    μ.p a * (lawOf r (kernel μ τ a) y * log (lawOf r (kernel μ τ a) y)))]
  simp_rw [he, sum_sub_distrib]
  ring

/-- All scales are fixed before the observation. A scale's record may
include a hidden retention flag as well as its signed differences. -/
structure Records (Ω L : Type*) (Z : L → Type*) where
  record : (l : L) → Ω → Z l
  unit : L → ℝ
  positive : ∀ l, 0 < unit l

variable {Z : L → Type*} [Fintype L] [∀ l, Fintype (Z l)] (R : Records Ω L Z)

/-- Weighted entropy part of the potential at a fixed set of records. -/
def potential (w : Ω → ℝ) := ∑ l, entropy (R.record l) w / R.unit l

/-- A single transcript charge controls all covered pairs simultaneously. -/
def spent (a : Ω) : ℝ := ∑ l, cost μ τ (R.record l) a / R.unit l

theorem spent_nonneg (a : Ω) : 0 ≤ spent μ τ R a :=
  sum_nonneg (fun l _ => div_nonneg (cost_nonneg μ τ _ _) (R.positive l).le)

theorem spent_fiber {a b : Ω} (h : τ a = τ b) : spent μ τ R a = spent μ τ R b := by
  simp only [spent, cost_fiber μ τ _ h]

theorem mean_spent :
    ∑ a, μ.p a * spent μ τ R a =
      potential R μ.p - ∑ a, μ.p a * potential R (kernel μ τ a) := by
  simp only [spent, potential, mul_sum, ← mul_div_assoc]
  rw [sum_comm, sum_comm (f := fun a l => μ.p a * entropy (R.record l) (kernel μ τ a) / R.unit l)]
  simp_rw [← sum_div, mean_cost, sub_div, sum_sub_distrib]

theorem paid {a : Ω} {J : ℝ} (h : spent μ τ R a ≤ J) (l : L) :
    cost μ τ (R.record l) a ≤ R.unit l * J := by
  rw [mul_comm, ← div_le_iff₀ (R.positive l)]
  exact (single_le_sum (f := fun k => cost μ τ (R.record k) a / R.unit k)
    (fun k _ => div_nonneg (cost_nonneg μ τ _ _) (R.positive k).le) (mem_univ l)).trans h

/-! ## Simultaneous control of both orientations -/

variable (G : Ω → Prop) (X Y₀ : Ω → Bool)

/-- Joint event that the input is retained and the two bits disagree in
the specified orientation. Taking G constantly true gives the ordinary event. -/
def oriented (o : Bool) (a : Ω) : Prop := G a ∧ X a = o ∧ Y₀ a = !o

/-- Joint probability of a mismatch, summed over both possible orientations. -/
def gap (w : Ω → ℝ) :=
  prob w (oriented G X Y₀ true) + prob w (oriented G X Y₀ false)

/-- Signed joint contrast. -/
def contrast (w : Ω → ℝ) :=
  prob w (oriented G X Y₀ true) - prob w (oriented G X Y₀ false)

/-- Joint probability of a retained one. -/
def ones (w : Ω → ℝ) := prob w (fun a => G a ∧ X a = true)

section
omit [Fintype L] [∀ l, Fintype (Z l)]

theorem gap_eq (w : Ω → ℝ) :
    gap G X Y₀ w = prob w (fun a => G a ∧ X a ≠ Y₀ a) := by
  unfold gap prob
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  by_cases h : G a <;> cases hx : X a <;> cases hy : Y₀ a <;>
    simp [flag, oriented, h, hx, hy]

theorem contrast_eq (w : Ω → ℝ) :
    contrast G X Y₀ w = ones G X w - ones G Y₀ w := by
  unfold contrast ones prob
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  by_cases h : G a <;> cases hx : X a <;> cases hy : Y₀ a <;>
    simp [flag, oriented, h, hx, hy]

theorem gap_nonneg {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) : 0 ≤ gap G X Y₀ w :=
  add_nonneg (prob_nonneg hw _) (prob_nonneg hw _)

theorem oriented_le {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (o : Bool) :
    prob w (oriented G X Y₀ o) ≤ gap G X Y₀ w := by
  unfold gap
  cases o
  · exact le_add_of_nonneg_left (prob_nonneg hw _)
  · exact le_add_of_nonneg_right (prob_nonneg hw _)

/-- One chosen scale supports the two readings and is at most C times
the total disagreement. Zero disagreement requires no scale. -/
def Covered (C : ℝ) : Prop :=
  0 < gap G X Y₀ μ.p →
    ∃ l, R.unit l ≤ gap G X Y₀ μ.p * C ∧ ∀ o, ∃ s : Finset (Z l),
      ∀ a, oriented G X Y₀ o a ↔ R.record l a ∈ s
end

/-- A single value J for this transcript works for every covered pair.
No union bound is taken over pairs or orientations. -/
theorem joint_motion {a : Ω} {J C : ℝ} (hj : spent μ τ R a ≤ J)
    (hcov : Covered μ R G X Y₀ C) (o : Bool) :
    |prob (kernel μ τ a) (oriented G X Y₀ o) - prob μ.p (oriented G X Y₀ o)| ≤
      gap G X Y₀ μ.p * rate (C * J) := by
  have hs := oriented_le G X Y₀ μ.nonneg o
  rcases (gap_nonneg G X Y₀ μ.nonneg).eq_or_lt with hz | hg
  · have he := le_antisymm (hs.trans hz.ge) (prob_nonneg μ.nonneg _)
    rw [prob_zero μ τ he a, he, ← hz, zero_mul, sub_self, abs_zero]
  obtain ⟨l, hl, hd⟩ := hcov hg
  obtain ⟨s, hs'⟩ := hd o
  rw [← law_event (R.record l) _ s _ hs', ← law_event (R.record l) μ.p s _ hs']
  refine event_bound (lawOf (R.record l) μ.p) (lawOf (R.record l) (kernel μ τ a))
    (fun _ => prob_nonneg μ.nonneg _)
    (fun _ => prob_nonneg (kernel_nonneg μ τ a) _)
    (fun _ he => prob_zero μ τ he a) _ ?_ ?_
  · rwa [law_event (R.record l) μ.p s _ hs']
  · rw [← mul_assoc]
    exact (paid μ τ R hj l).trans (mul_le_mul_of_nonneg_right hl
      ((spent_nonneg μ τ R a).trans hj))

private theorem combine_errors {p q p' q' B : ℝ}
    (h₁ : |p' - p| ≤ B) (h₀ : |q' - q| ≤ B) :
    |(p' + q') - (p + q)| + |(p' - q') - (p - q)| ≤ 2 * B := by
  obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₀l, h₀u⟩ := abs_le.mp h₀
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_add, add_max, max_le_iff]
  constructor <;> constructor <;> linarith

theorem gap_contrast_motion {a : Ω} {J C : ℝ} (hj : spent μ τ R a ≤ J)
    (hcov : Covered μ R G X Y₀ C) :
    |gap G X Y₀ (kernel μ τ a) - gap G X Y₀ μ.p| +
      |contrast G X Y₀ (kernel μ τ a) - contrast G X Y₀ μ.p| ≤
      2 * (gap G X Y₀ μ.p * rate (C * J)) :=
  combine_errors (joint_motion μ τ R G X Y₀ hj hcov true)
    (joint_motion μ τ R G X Y₀ hj hcov false)

/-! ## Conditioning on an unrevealed retained event -/

/-- Likelihood ratio z'/z of the observed transcript. -/
def likelihood (a : Ω) := prob (kernel μ τ a) G / prob μ.p G

/-- Change of the likelihood from its old value one. -/
def shift (a : Ω) := |likelihood μ τ G a - 1|

/-- Common relative movement multiplier. Set to zero on fibers with
no retained mass, by the real division convention. -/
def omega (I : ℝ) (a : Ω) := 2 * ((rate I + shift μ τ G a) / likelihood μ τ G a)

section
omit [Fintype L] [∀ l, Fintype (Z l)]

theorem likelihood_nonneg (a : Ω) : 0 ≤ likelihood μ τ G a :=
  div_nonneg (prob_nonneg (kernel_nonneg μ τ a) _) (prob_nonneg μ.nonneg _)

theorem omega_nonneg {I : ℝ} (hI : 0 ≤ I) (a : Ω) : 0 ≤ omega μ τ G I a :=
  mul_nonneg (by norm_num)
    (div_nonneg (add_nonneg (rate_nonneg hI) (abs_nonneg _)) (likelihood_nonneg μ τ G a))

theorem scaled_omega {I : ℝ} (hI : 0 ≤ I) (a : Ω) :
    likelihood μ τ G a * omega μ τ G I a ≤ 2 * (rate I + shift μ τ G a) := by
  unfold omega
  rw [mul_left_comm]
  rcases (likelihood_nonneg μ τ G a).eq_or_lt with he | he
  · rw [← he, zero_mul, mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (rate_nonneg hI) (abs_nonneg _))
  · rw [mul_div_cancel₀ _ he.ne']

private theorem convert_joint {p q g z z' U : ℝ} (hp : 0 ≤ p) (hpg : p ≤ g)
    (hz : 0 < z) (hz' : 0 < z') (he : |q - p| ≤ g * U) :
    |q / z' - p / z| ≤ g / z * ((U + |z' / z - 1|) / (z' / z)) := by
  have hid : (q / z' - p / z) * (z' / z) =
      ((q - p) + -(z' / z - 1) * p) / z := by field_simp; ring
  rw [← mul_div_assoc, le_div_iff₀ (div_pos hz' hz), ← abs_of_pos (div_pos hz' hz),
    ← abs_mul, abs_of_pos (div_pos hz' hz), hid, abs_div, abs_of_pos hz, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hz.le
  rw [abs_mul, abs_neg, abs_of_nonneg hp, mul_add, mul_comm g |z' / z - 1|]
  exact add_le_add he (mul_le_mul_of_nonneg_left hpg (abs_nonneg _))
end

/-- Neither orientation divides by its own probability. -/
theorem conditional_oriented {a : Ω} {J C : ℝ} (hj : spent μ τ R a ≤ J)
    (hcov : Covered μ R G X Y₀ C) (hz : 0 < prob μ.p G)
    (hz' : 0 < prob (kernel μ τ a) G) (o : Bool) :
    |prob (kernel μ τ a) (oriented G X Y₀ o) / prob (kernel μ τ a) G -
      prob μ.p (oriented G X Y₀ o) / prob μ.p G| ≤
      gap G X Y₀ μ.p / prob μ.p G * (omega μ τ G (C * J) a / 2) := by
  rw [omega, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact convert_joint (prob_nonneg μ.nonneg _) (oriented_le G X Y₀ μ.nonneg o)
    hz hz' (joint_motion μ τ R G X Y₀ hj hcov o)

/-- Both the conditional disagreement and the signed conditional contrast
are controlled by the same relative multiplier. -/
theorem conditional_motion {a : Ω} {J C : ℝ} (hj : spent μ τ R a ≤ J)
    (hcov : Covered μ R G X Y₀ C) (hz : 0 < prob μ.p G)
    (hz' : 0 < prob (kernel μ τ a) G) :
    |gap G X Y₀ (kernel μ τ a) / prob (kernel μ τ a) G - gap G X Y₀ μ.p / prob μ.p G| +
    |contrast G X Y₀ (kernel μ τ a) / prob (kernel μ τ a) G -
      contrast G X Y₀ μ.p / prob μ.p G| ≤
    omega μ τ G (C * J) a * (gap G X Y₀ μ.p / prob μ.p G) := by
  have h := combine_errors (conditional_oriented μ τ R G X Y₀ hj hcov hz hz' true)
    (conditional_oriented μ τ R G X Y₀ hj hcov hz hz' false)
  simp only [gap, contrast, add_div, sub_div]
  exact h.trans_eq (by unfold gap; ring)

/-! ## The retained law and rare transcript events -/

section
omit [Fintype L] [∀ l, Fintype (Z l)]

def avg (f : Ω → ℝ) := ∑ a, μ.p a * f a

def retained (f : Ω → ℝ) := avg μ (fun a => flag G a * f a) / prob μ.p G

theorem avg_const (c : ℝ) : avg μ (fun _ => c) = c := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem avg_add (f g : Ω → ℝ) :
    avg μ (fun a => f a + g a) = avg μ f + avg μ g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : Ω → ℝ) :
    avg μ (fun a => f a - g a) = avg μ f - avg μ g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_scale (c : ℝ) (f : Ω → ℝ) : avg μ (fun a => c * f a) = c * avg μ f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem avg_mono {f g : Ω → ℝ} (h : ∀ a, 0 < μ.p a → f a ≤ g a) : avg μ f ≤ avg μ g := by
  apply sum_le_sum
  intro a _
  rcases (μ.nonneg a).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h a hp) hp.le

theorem avg_nonneg {f : Ω → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg μ f :=
  sum_nonneg (fun a _ => mul_nonneg (μ.nonneg a) (h a))

theorem avg_prob (E : Ω → Prop) :
    avg μ (fun a => prob (kernel μ τ a) E) = prob μ.p E := mean_prob μ τ E

/-- Change of measure for an arbitrary transcript-dependent real statistic. -/
theorem likelihood_identity (f : Ω → ℝ) (hf : ∀ a b, τ a = τ b → f a = f b) :
    retained μ G f = avg μ (fun a => likelihood μ τ G a * f a) := by
  have he (a : Ω) :
      posterior μ τ (fun b => flag G b * f b) a = prob (kernel μ τ a) G * f a := by
    rw [posterior, prob, sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases h : τ b = τ a
    · rw [hf b a h, mul_assoc]
    · simp [kernel, h]
  unfold retained avg likelihood
  rw [← mean_posterior μ τ (fun a => flag G a * f a)]
  simp only [he, div_mul_eq_mul_div, ← mul_div_assoc, sum_div]

/-- Likelihood error on an ordinary transcript. -/
theorem shift_le {r : ℝ} (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r)
    {a : Ω} (ha : 0 < μ.p a) :
    shift μ τ G a ≤ 2 * (r + 1 - prob (kernel μ τ a) G) := by
  have h₀ := prob_le_one μ.nonneg μ.total G
  have h₁ := prob_le_one (kernel_nonneg μ τ a) (kernel_total μ τ ha) G
  have hzp : 0 < prob μ.p G := by linarith
  rw [shift, likelihood, div_sub_one hzp.ne', abs_div, abs_of_pos hzp, div_le_iff₀ hzp]
  have hb := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 2 * (r + 1 - prob (kernel μ τ a) G) by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem mean_shift {r : ℝ} (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r) :
    avg μ (shift μ τ G) ≤ 4 * r := by
  refine (avg_mono μ (g := fun a => 2 * (r + 1 - prob (kernel μ τ a) G))
    (fun _ ha => shift_le μ τ G hz hr ha)).trans ?_
  rw [avg_scale, avg_sub, avg_const, avg_prob]
  linarith

/-- Probability under the ordinary law is at most the retained probability
plus the discarded mass. This does not assume independence. -/
theorem prob_le_retained (E : Ω → Prop) (hz : 0 < prob μ.p G) :
    prob μ.p E ≤ retained μ G (flag E) + (1 - prob μ.p G) := by
  have h : avg μ (flag E) ≤
      avg μ (fun a => (flag G a * flag E a) + (1 - flag G a)) := by
    apply avg_mono
    intro a _
    unfold flag
    split <;> split <;> norm_num
  rw [avg_add, avg_sub, avg_const] at h
  refine h.trans (add_le_add_left ?_ _)
  apply (le_div_iff₀ hz).mpr
  exact mul_le_of_le_one_right (avg_nonneg μ (fun a => by
    unfold flag; split <;> split <;> norm_num)) (prob_le_one μ.nonneg μ.total G)

/-- Finite Cauchy-Schwarz, localized to the event E. -/
theorem avg_sqrt_event (I : Ω → ℝ) (hI : ∀ a, 0 ≤ I a) (E : Ω → Prop) :
    avg μ (fun a => √(I a) * flag E a) ≤ √(avg μ I) * √(prob μ.p E) := by
  have hh (a : Ω) : 0 ≤ flag E a := by unfold flag; split <;> simp
  have he (a : Ω) : μ.p a * (√(I a) * flag E a) =
      √(μ.p a * I a) * √(μ.p a * flag E a) := by
    rw [sqrt_mul (μ.nonneg a), sqrt_mul (μ.nonneg a)]
    have hf : √(flag E a) = flag E a := by unfold flag; split <;> simp
    rw [hf, mul_mul_mul_comm, ← sq, sq_sqrt (μ.nonneg a)]
  simp only [avg, prob, he]
  exact Real.sum_sqrt_mul_sqrt_le _ (fun a => mul_nonneg (μ.nonneg a) (hI a))
    (fun a => mul_nonneg (μ.nonneg a) (hh a))

theorem avg_rate (I : Ω → ℝ) (hI : ∀ a, 0 ≤ I a) :
    avg μ (fun a => rate (I a)) ≤ rate (avg μ I) := by
  have hc := avg_sqrt_event μ I hI (fun _ => True)
  simp only [prob, flag, ite_true, mul_one, μ.total, sqrt_one] at hc
  unfold rate
  rw [avg_add, avg_scale]
  linarith

private theorem sqrt_remove {η p g r : ℝ} (hη : 0 ≤ η) (hg : 0 ≤ g)
    (hr : 0 ≤ r) (he : p ≤ g + r) :
    √η * √p ≤ √(η * g) + (η + r) / 2 := by
  rw [← sqrt_mul hη]
  have hpos := mul_nonneg (sqrt_nonneg (η * g)) (add_nonneg hη hr)
  have hsq : η * p ≤ (√(η * g) + (η + r) / 2) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left he hη, sq_nonneg (η - r), hpos,
      sq_sqrt (mul_nonneg hη hg)]
  exact (sqrt_le_sqrt hsq).trans_eq (sqrt_sq (by positivity))

/-- Rare-event estimate with explicit constants. I is any nonnegative
transcript charge, for example the total gain multiplied by the scale
distortion from the conditional floor. -/
theorem conditional_rare (I : Ω → ℝ) (hI : ∀ a, 0 ≤ I a)
    (hIt : ∀ a b, τ a = τ b → I a = I b)
    (E : Ω → Prop) (hE : ∀ a b, τ a = τ b → (E a ↔ E b))
    {r : ℝ} (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r) :
    retained μ G (fun a => omega μ τ G (I a) a * flag E a) ≤
      4 * √(avg μ I * retained μ G (flag E)) + 4 * avg μ I + 10 * r := by
  have hzp : 0 < prob μ.p G := by linarith
  have hrp : 0 ≤ r := by linarith [prob_le_one μ.nonneg μ.total G]
  have he : prob μ.p E ≤ retained μ G (flag E) + r :=
    (prob_le_retained μ G E hzp).trans (add_le_add_right hr _)
  have hgn : 0 ≤ retained μ G (flag E) :=
    div_nonneg (avg_nonneg μ (fun _ => by unfold flag; split <;> split <;> norm_num)) hzp.le
  have hcs := (avg_sqrt_event μ I hI E).trans
    (sqrt_remove (avg_nonneg μ hI) hgn hrp he)
  rw [likelihood_identity μ τ G _ (by
    intro a b h
    simp only [omega, shift, likelihood, prob_fiber μ τ G h, hIt a b h, flag, hE a b h])]
  refine (avg_mono μ (g := fun a => 2 * (I a + 2 * (√(I a) * flag E a) + shift μ τ G a))
    (fun a _ => ?_)).trans ?_
  · by_cases h : E a
    · simp only [flag, ite_eq_left h, mul_one]
      exact scaled_omega μ τ G (hI a) a
    · simp only [flag, ite_eq_right h, mul_zero, add_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (hI a) (abs_nonneg _))
  · rw [avg_scale, avg_add, avg_add, avg_scale]
    linarith only [hcs, mean_shift μ τ G hz hr]

/-- Whole-law form of the bound. -/
theorem conditional_all (I : Ω → ℝ) (hI : ∀ a, 0 ≤ I a)
    (hIt : ∀ a b, τ a = τ b → I a = I b)
    {r : ℝ} (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r) :
    retained μ G (fun a => omega μ τ G (I a) a) ≤
      4 * √(avg μ I) + 4 * avg μ I + 10 * r := by
  have hzp : 0 < prob μ.p G := by linarith
  have he : retained μ G (flag fun _ => True) = 1 := by
    simp only [retained, flag, ite_true, mul_one]
    exact div_self hzp.ne'
  simpa only [flag, ite_true, mul_one, he] using
    conditional_rare μ τ G I hI hIt (fun _ => True) (by simp) hz hr

/-! ## The likelihood-weighted displacement used for sampled prices -/

/-- Ordinary and conditional probabilities of a membership bit. -/
def bit (w : Ω → ℝ) := prob w (fun a => X a = true)

def center (w : Ω → ℝ) := ones G X w / prob w G

def ordinary (a : Ω) := bit X (kernel μ τ a) - bit X μ.p

def delta (a : Ω) :=
  likelihood μ τ G a * (center G X (kernel μ τ a) - center G X μ.p)

def noise (r : ℝ) (a : Ω) := r + 1 - prob (kernel μ τ a) G

theorem center_bounds {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    0 ≤ center G X w ∧ center G X w ≤ 1 := by
  constructor
  · exact div_nonneg (prob_nonneg hw _) (prob_nonneg hw _)
  · rcases (prob_nonneg hw G).eq_or_lt with he | hp
    · simp [center, ← he]
    · exact (div_le_one hp).mpr (prob_mono hw (fun _ h => h.1))

theorem mass_center {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    prob w G * center G X w = ones G X w := by
  rcases (prob_nonneg hw G).eq_or_lt with he | hp
  · have h : ones G X w ≤ prob w G := prob_mono hw (fun _ ha => ha.1)
    rw [← he, zero_mul]
    exact le_antisymm (prob_nonneg hw _) (h.trans he.ge)
  · exact mul_div_cancel₀ _ hp.ne'

/-- Conditioning on G changes a bit mean by at most the removed mass,
including the case of a zero retained posterior. -/
theorem center_error {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) :
    |center G X w - bit X w| ≤ 1 - prob w G := by
  have hl : ones G X w ≤ bit X w := prob_mono hw (fun _ ha => ha.2)
  have hu : bit X w ≤ ones G X w + (1 - prob w G) := by
    unfold bit ones prob
    rw [← ht, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum (fun a _ => ?_)
    by_cases hg : G a <;> cases hx : X a <;> simp [flag, hg, hx, hw a]
  rw [← mass_center G X hw] at hl hu
  obtain ⟨h₁, h₂⟩ := center_bounds G X hw
  have hn := sub_nonneg.mpr (prob_le_one hw ht G)
  exact abs_sub_le_iff.mpr ⟨by nlinarith only [hl, mul_le_of_le_one_right hn h₂],
    by nlinarith only [hu, mul_nonneg hn h₁]⟩

theorem delta_null {a : Ω} (h : prob (kernel μ τ a) G = 0) :
    delta μ τ G X a = 0 := by
  simp only [delta, likelihood, h, zero_div, zero_mul]

theorem noise_nonneg {r : ℝ} (hr : 1 - prob μ.p G ≤ r)
    {a : Ω} (ha : 0 < μ.p a) : 0 ≤ noise μ τ G r a := by
  unfold noise
  linarith [prob_le_one μ.nonneg μ.total G,
    prob_le_one (kernel_nonneg μ τ a) (kernel_total μ τ ha) G]

theorem mean_noise {r : ℝ} (hr : 1 - prob μ.p G ≤ r) :
    avg μ (noise μ τ G r) ≤ 2 * r := by
  unfold noise
  rw [avg_sub, avg_const, avg_prob]
  linarith

/-- The sup norm comparison is simultaneous because the right side is
independent of the selected bit. -/
theorem delta_error {r : ℝ} (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r)
    {a : Ω} (ha : 0 < μ.p a) :
    |delta μ τ G X a - ordinary μ τ X a| ≤ 3 * noise μ τ G r a := by
  have h₀ := center_error G X μ.nonneg μ.total
  have h₁ := center_error G X (kernel_nonneg μ τ a) (kernel_total μ τ ha)
  have hdiff : |center G X (kernel μ τ a) - center G X μ.p| ≤ 1 := by
    obtain ⟨h₀l, h₀u⟩ := center_bounds G X μ.nonneg
    obtain ⟨h₁l, h₁u⟩ := center_bounds G X (kernel_nonneg μ τ a)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hid : delta μ τ G X a - ordinary μ τ X a =
      (likelihood μ τ G a - 1) * (center G X (kernel μ τ a) - center G X μ.p) +
      ((center G X (kernel μ τ a) - bit X (kernel μ τ a)) - (center G X μ.p - bit X μ.p)) := by
    unfold delta ordinary
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hs := (mul_le_of_le_one_right (abs_nonneg (likelihood μ τ G a - 1)) hdiff).trans
    (shift_le μ τ G hz hr ha)
  have ht := abs_sub_le (center G X (kernel μ τ a) - bit X (kernel μ τ a)) 0
    (center G X μ.p - bit X μ.p)
  rw [sub_zero, zero_sub, abs_neg] at ht
  unfold noise
  linarith only [h₀, h₁, hs, ht, hr]

theorem delta_contrast (a : Ω) :
    delta μ τ G X a - delta μ τ G Y₀ a = likelihood μ τ G a *
      (contrast G X Y₀ (kernel μ τ a) / prob (kernel μ τ a) G -
        contrast G X Y₀ μ.p / prob μ.p G) := by
  simp only [delta, center, contrast_eq, sub_div]
  ring

theorem ordinary_contrast (a : Ω) :
    ordinary μ τ X a - ordinary μ τ Y₀ a =
      contrast (fun _ => True) X Y₀ (kernel μ τ a) -
      contrast (fun _ => True) X Y₀ μ.p := by
  simp only [ordinary, bit, contrast_eq, ones, true_and]
  ring

end

theorem ordinary_motion {a : Ω} {J C : ℝ} (hj : spent μ τ R a ≤ J)
    (hcov : Covered μ R (fun _ => True) X Y₀ C) :
    |ordinary μ τ X a - ordinary μ τ Y₀ a| ≤
      2 * (gap (fun _ => True) X Y₀ μ.p * rate (C * J)) := by
  rw [ordinary_contrast]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans
    (gap_contrast_motion μ τ R (fun _ => True) X Y₀ hj hcov)

/-- First pointwise inequality in the motion lemma. The multiplier only
uses the transcript cost and retained masses, irrespective of the pair. -/
theorem delta_motion {a : Ω} {J C r : ℝ} (ha : 0 < μ.p a)
    (hj : spent μ τ R a ≤ J) (hc : 0 ≤ C)
    (hcov : Covered μ R G X Y₀ C)
    (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r) :
    |delta μ τ G X a - delta μ τ G Y₀ a| ≤
      2 * (rate (C * J) + 2 * noise μ τ G r a) * (gap G X Y₀ μ.p / prob μ.p G) := by
  have hI := mul_nonneg hc ((spent_nonneg μ τ R a).trans hj)
  have hg := div_nonneg (gap_nonneg G X Y₀ μ.nonneg) (prob_nonneg μ.nonneg G)
  rcases (prob_nonneg (kernel_nonneg μ τ a) G).eq_or_lt with he | hp
  · rw [delta_null μ τ G X he.symm, delta_null μ τ G Y₀ he.symm, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (rate_nonneg hI)
      (mul_nonneg (by norm_num) (noise_nonneg μ τ G hr ha)))) hg
  have ht := conditional_motion μ τ R G X Y₀ hj hcov (by linarith) hp
  rw [delta_contrast, abs_mul, abs_of_nonneg (likelihood_nonneg μ τ G a)]
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (abs_nonneg _)).trans ht)
    (likelihood_nonneg μ τ G a)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((scaled_omega μ τ G hI a).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (shift_le μ τ G hz hr ha) _) (by norm_num))) hg

/-! ## From scale coverage to one uniform transcript estimate -/

section
omit [Fintype L] [∀ l, Fintype (Z l)]

/-- Ordinary disagreement is at most retained joint disagreement plus
the discarded mass. -/
theorem gap_le_joint :
    gap (fun _ => True) X Y₀ μ.p ≤ gap G X Y₀ μ.p + (1 - prob μ.p G) := by
  rw [gap_eq, gap_eq]
  unfold prob
  rw [← μ.total, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum (fun a _ => ?_)
  by_cases hg : G a <;> by_cases hd : X a = Y₀ a <;> simp [flag, hg, hd, μ.nonneg a]

/-- A dyadic scale u at most twice the larger of the ordinary disagreement
and r can be charged at factor C if the floor γ satisfies 2(γ+r) ≤ Cγ. -/
theorem covered_of_floor {r γ C : ℝ} (hr : 1 - prob μ.p G ≤ r)
    (hC : 2 ≤ C) (hγ : 2 * (γ + r) ≤ γ * C)
    (hfloor : 0 < gap G X Y₀ μ.p → γ ≤ gap G X Y₀ μ.p)
    (hread : 0 < gap G X Y₀ μ.p → ∃ l,
      R.unit l ≤ 2 * max (gap (fun _ => True) X Y₀ μ.p) r ∧
      ∀ o, ∃ s : Finset (Z l), ∀ a, oriented G X Y₀ o a ↔ R.record l a ∈ s) :
    Covered μ R G X Y₀ C := by
  intro hg
  obtain ⟨l, hl, hd⟩ := hread hg
  refine ⟨l, hl.trans ?_, hd⟩
  have hmax : max (gap (fun _ => True) X Y₀ μ.p) r ≤ gap G X Y₀ μ.p + r :=
    max_le ((gap_le_joint μ G X Y₀).trans (add_le_add_right hr _)) (le_add_of_nonneg_left hg.le)
  have hm := mul_nonneg (sub_nonneg.mpr (hfloor hg)) (sub_nonneg.mpr hC)
  linarith only [hmax, hm, hγ]
end

/-- The charged entropy drop and any additional nonnegative transcript
charge J minus the entropy term pay for one common relative multiplier.
The event bound holds for every transcript event, including the full space. -/
theorem simultaneous (J : Ω → ℝ) (hj : ∀ a, spent μ τ R a ≤ J a)
    (hJt : ∀ a b, τ a = τ b → J a = J b) {C r : ℝ} (hC : 0 ≤ C)
    (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r) :
    ∃ W : Ω → ℝ, (∀ a, 0 ≤ W a) ∧ (∀ a b, τ a = τ b → W a = W b) ∧
      (∀ a, 0 < prob (kernel μ τ a) G → ∀ X Y₀ : Ω → Bool, Covered μ R G X Y₀ C →
        (|gap G X Y₀ (kernel μ τ a) / prob (kernel μ τ a) G - gap G X Y₀ μ.p / prob μ.p G| +
        |contrast G X Y₀ (kernel μ τ a) / prob (kernel μ τ a) G -
          contrast G X Y₀ μ.p / prob μ.p G| ≤ W a * (gap G X Y₀ μ.p / prob μ.p G)) ∧
        ∀ o : Bool, |prob (kernel μ τ a) (oriented G X Y₀ o) / prob (kernel μ τ a) G -
          prob μ.p (oriented G X Y₀ o) / prob μ.p G| ≤
          gap G X Y₀ μ.p / prob μ.p G * (W a / 2)) ∧
      ∀ E : Ω → Prop, (∀ a b, τ a = τ b → (E a ↔ E b)) →
        retained μ G (fun a => W a * flag E a) ≤
          4 * √(C * avg μ J * retained μ G (flag E)) + 4 * (C * avg μ J) + 10 * r := by
  have hn (a : Ω) : 0 ≤ C * J a := mul_nonneg hC ((spent_nonneg μ τ R a).trans (hj a))
  refine ⟨fun a => omega μ τ G (C * J a) a, fun a => omega_nonneg μ τ G (hn a) a, ?_, ?_, ?_⟩
  · intro a b he
    simp only [omega, shift, likelihood, hJt a b he, prob_fiber μ τ G he]
  · intro a h X Y₀ hcov
    exact ⟨conditional_motion μ τ R G X Y₀ (hj a) hcov (by linarith) h,
      conditional_oriented μ τ R G X Y₀ (hj a) hcov (by linarith) h⟩
  · intro E hE
    have ht := conditional_rare μ τ G (fun a => C * J a) hn
      (fun a b he => congrArg (C * ·) (hJt a b he)) E hE hz hr
    rwa [avg_scale] at ht

end

end SFM.Movement
