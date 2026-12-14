module

public import SFM.BucketCost
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Maxima and tail probabilities for finite query programs

The two pilots each take a maximum over independent draws. Independence
here comes from repeating a program through `bind`. No positivity of the
table values or of an unobserved calibration scale is imposed.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SampleGrid SampleGrid.Program

noncomputable section

variable {α β : Type*} {f : Finset α → ℝ}

theorem mean_mono (f : Finset α → ℝ) {g h : β → ℝ} (hle : ∀ x, g x ≤ h x)
    (p : Program α β) : mean f g p ≤ mean f h p := by
  induction p with
  | done x => exact hle x
  | ask _ _ ih => exact ih _
  | toss q hq l r il ir =>
    exact add_le_add (mul_le_mul_of_nonneg_left il hq.1)
      (mul_le_mul_of_nonneg_left ir (sub_nonneg.mpr hq.2))

theorem mean_const (f : Finset α → ℝ) (c : ℝ) (p : Program α β) :
    mean f (fun _ => c) p = c := by
  induction p with
  | done => rfl
  | ask _ _ ih => exact ih _
  | toss q hq l r il ir => rw [mean, il, ir]; ring

theorem mean_add (f : Finset α → ℝ) (g h : β → ℝ) (p : Program α β) :
    mean f (fun x => g x + h x) p = mean f g p + mean f h p := by
  induction p with
  | done => rfl
  | ask _ _ ih => exact ih _
  | toss q hq l r il ir => rw [mean, mean, mean, il, ir]; ring

theorem mean_left (f : Finset α → ℝ) (a : ℝ) (g : β → ℝ) (p : Program α β) :
    mean f (fun x => a * g x) p = a * mean f g p := by
  induction p with
  | done => rfl
  | ask _ _ ih => exact ih _
  | toss q hq l r il ir => rw [mean, mean, il, ir]; ring

theorem mean_right (f : Finset α → ℝ) (a : ℝ) (g : β → ℝ) (p : Program α β) :
    mean f (fun x => g x * a) p = mean f g p * a := by
  simp only [mul_comm _ a, mean_left]

/-- A zero mean for a nonnegative test excludes every strictly positive
outcome with positive probability. This covers zero budgets in Markov's bound. -/
theorem mean_zero_transfer {g h : β → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hz : ∀ x, g x = 0 → h x = 0) {p : Program α β}
    (he : mean f g p ≤ 0) : mean f h p = 0 := by
  induction p with
  | done x => exact hz x (le_antisymm he (hg x))
  | ask _ _ ih => exact ih _ he
  | toss q hq l r il ir =>
    have h₁ := mul_nonneg hq.1 (mean_nonneg f hg l)
    have h₂ := mul_nonneg (sub_nonneg.mpr hq.2) (mean_nonneg f hg r)
    rw [mean] at he ⊢
    have hl : q * mean f g l = 0 := by linarith only [h₁, h₂, he]
    have hr : (1 - q) * mean f g r = 0 := by linarith only [h₁, h₂, he]
    have el : q * mean f h l = 0 :=
      mul_eq_zero.mpr ((mul_eq_zero.mp hl).imp_right fun e => il e.le)
    have er : (1 - q) * mean f h r = 0 :=
      mul_eq_zero.mpr ((mul_eq_zero.mp hr).imp_right fun e => ir e.le)
    rw [el, er, zero_add]

def below (a x : ℝ) : ℝ := if a ≤ x then 0 else 1

def above (a x : ℝ) : ℝ := if x ≤ a then 0 else 1

def positivePart (x : ℝ) : ℝ := max 0 x

theorem below_range (a x : ℝ) : 0 ≤ below a x ∧ below a x ≤ 1 := by
  unfold below
  split <;> simp

theorem below_mono {a b : ℝ} (hab : a ≤ b) (x : ℝ) : below a x ≤ below b x := by
  by_cases hx : b ≤ x
  · simp [below, hx, hab.trans hx]
  · rw [below, below, ite_eq_right hx]
    split <;> simp

theorem mean_below_range (f : Finset α → ℝ) (a : ℝ) (p : Program α ℝ) :
    0 ≤ mean f (below a) p ∧ mean f (below a) p ≤ 1 :=
  ⟨mean_nonneg f (fun x => (below_range a x).1) p,
    (mean_mono f (g := below a) (h := fun _ => 1) (fun x => (below_range a x).2) p).trans_eq
      (mean_one f p)⟩

theorem mean_below_complement (f : Finset α → ℝ) (a : ℝ) (p : Program α ℝ) :
    mean f (below a) p + mean f (fun x => if a ≤ x then 1 else 0) p = 1 := by
  rw [← mean_add]
  have h : (fun x => below a x + if a ≤ x then (1 : ℝ) else 0) = fun _ => 1 := by
    funext x
    unfold below
    split <;> simp
  rw [h, mean_one]

theorem upper_tail {p : Program α ℝ} {a : ℝ}
    (ha : 0 ≤ a) (he : mean f positivePart p ≤ a) :
    mean f (above (100 * a)) p ≤ 1 / 100 := by
  rcases ha.eq_or_lt with h | h
  · subst a
    have hz : mean f (above (100 * 0)) p = 0 := by
      refine mean_zero_transfer (fun x => le_max_left _ x) ?_ he
      intro x hx
      have hle : x ≤ 0 := (le_max_right _ x).trans_eq hx
      simp [above, hle]
    rw [hz]
    norm_num
  · have hle (x : ℝ) : 100 * a * above (100 * a) x ≤ positivePart x := by
      unfold above positivePart
      split
      · rw [mul_zero]
        exact le_max_left _ _
      · next hx => rw [mul_one]; exact (le_of_not_ge hx).trans (le_max_right _ _)
    have ht := (mean_mono f hle p).trans he
    rw [mean_left] at ht
    apply le_of_mul_le_mul_left _ h
    linarith only [ht]

/-- A maximum over an indexed list of independent experiments, with zero
included so that the result is always nonnegative. -/
def peak (p : ℕ → Program α ℝ) : ℕ → Program α ℝ
  | 0 => .done 0
  | n + 1 => bind (fun x => bind (fun y => .done (max x y)) (p n)) (peak p n)

theorem calls_peak {p : ℕ → Program α ℝ} {q : ℕ} (n : ℕ)
    (h : ∀ j < n, Calls q (p j)) : Calls (n * q) (peak p n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [peak, Nat.succ_mul]
    apply Calls.bind (ih fun j hj => h j (Nat.lt_succ_of_lt hj))
    exact fun _ => Calls.bind (q' := 0) (h n (Nat.lt_succ_self _)) fun _ => True.intro

theorem every_transfer {P Q : β → Prop} {p : Program α β} (hp : Every f P p)
    (h : ∀ x, P x → Q x) : Every f Q p := by
  induction p with
  | done x => exact h x hp
  | ask _ _ ih => exact ih _ hp
  | toss q hq l r il ir => exact ⟨il hp.1, ir hp.2⟩

theorem every_then {γ : Type*} {P : β → Prop} {Q : γ → Prop} {p : Program α β}
    {k : β → Program α γ} (hp : Every f P p) (h : ∀ x, P x → Every f Q (k x)) :
    Every f Q (bind k p) := by
  induction p with
  | done x => exact h x hp
  | ask _ _ ih => exact ih _ hp
  | toss q hq l r il ir => exact ⟨il hp.1, ir hp.2⟩

theorem mean_on_every {P : β → Prop} {p : Program α β} (hp : Every f P p)
    {g h : β → ℝ} (hle : ∀ x, P x → g x ≤ h x) : mean f g p ≤ mean f h p := by
  induction p with
  | done x => exact hle x hp
  | ask _ _ ih => exact ih _ hp
  | toss q hq l r il ir =>
    exact add_le_add (mul_le_mul_of_nonneg_left (il hp.1) hq.1)
      (mul_le_mul_of_nonneg_left (ir hp.2) (sub_nonneg.mpr hq.2))

theorem every_peak (f : Finset α → ℝ) (p : ℕ → Program α ℝ) (n : ℕ) :
    Every f (fun z => 0 ≤ z) (peak p n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [peak]
    exact every_then ih fun x hx => every_bind _ _ _ _ fun y => hx.trans (le_max_left x y)

theorem mean_peak {p : ℕ → Program α ℝ} {a : ℝ} (n : ℕ)
    (h : ∀ j < n, mean f positivePart (p j) ≤ a) :
    mean f positivePart (peak p n) ≤ n * a := by
  induction n with
  | zero => simp [peak, mean, positivePart]
  | succ n ih =>
    rw [peak, mean_bind, Nat.cast_succ, add_mul, one_mul]
    have hs (x y : ℝ) : positivePart (max x y) ≤ positivePart x + positivePart y := by
      unfold positivePart
      exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
        (max_le ((le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _)))
          ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))))
    calc
      _ ≤ mean f (fun x => positivePart x + mean f positivePart (p n)) (peak p n) := by
        apply mean_mono
        intro x
        rw [mean_bind]
        refine (mean_mono f (g := fun y => positivePart (max x y))
          (h := fun y => positivePart x + positivePart y) (hs x) _).trans_eq ?_
        rw [mean_add, mean_const]
      _ ≤ _ := by
        rw [mean_add, mean_const]
        exact add_le_add (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self _))

theorem below_peak_step (f : Finset α → ℝ) (p : ℕ → Program α ℝ) (n : ℕ) (a : ℝ) :
    mean f (below a) (peak p (n + 1)) =
      mean f (below a) (peak p n) * mean f (below a) (p n) := by
  have he (x y : ℝ) : below a (max x y) = below a x * below a y := by
    unfold below
    by_cases hx : a ≤ x <;> by_cases hy : a ≤ y <;> simp [le_max_iff, hx, hy]
  simp only [peak, mean_bind, mean, he, mean_left, mean_right]

theorem below_peak_le (f : Finset α → ℝ) (p : ℕ → Program α ℝ) {j n : ℕ} (hj : j < n)
    (a : ℝ) : mean f (below a) (peak p n) ≤ mean f (below a) (p j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below_peak_step]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact (mul_le_of_le_one_right (mean_below_range f _ _).1
        (mean_below_range f _ _).2).trans (ih h)
    · exact mul_le_of_le_one_left (mean_below_range f _ _).1 (mean_below_range f _ _).2

theorem below_repeat (f : Finset α → ℝ) (p : Program α ℝ) (n : ℕ) (a : ℝ) :
    mean f (below a) (peak (fun _ => p) n) ≤ mean f (below a) p ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact (mean_below_range f _ _).2
  | succ n ih =>
    rw [below_peak_step, pow_succ]
    exact mul_le_mul_of_nonneg_right ih (mean_below_range f _ _).1

/-- The numerical amplification used for the bucket trials. -/
theorem decay {L : ℕ} (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x)
    (hs : x + 3 / (512 * (L : ℝ)) ≤ 1) : x ^ (1024 * L) ≤ 1 / 100 := by
  let p : ℝ := 3 / (512 * L)
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hp : 0 ≤ p := by unfold p; positivity
  have h₁ : x * (1 + p) ≤ 1 := by
    have hle : x ≤ 1 := by change x + p ≤ 1 at hs; linarith only [hs, hp]
    change x + p ≤ 1 at hs
    linarith only [hs, mul_le_of_le_one_left hp hle]
  have h₂ : (11 : ℝ) / 8 ≤ (1 + p) ^ (64 * L) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ p) _)
    unfold p
    push_cast
    field_simp
    linarith only
  have h₃ : x ^ (64 * L) ≤ 8 / 11 := by
    have ha := pow_le_pow_left₀ (mul_nonneg hx (by linarith : 0 ≤ 1 + p)) h₁ (64 * L)
    rw [mul_pow, one_pow] at ha
    linarith only [(mul_le_mul_of_nonneg_left h₂ (pow_nonneg hx (64 * L))).trans ha]
  rw [show 1024 * L = 64 * L * 16 by omega, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hx _) h₃ 16).trans (by norm_num)

end

end SFM.Bucket

