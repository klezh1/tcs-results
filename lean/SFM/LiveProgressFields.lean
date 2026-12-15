module

public import SFM.LiveProgressPressure
public import SFM.LiveProgressAllowance

/-!
# The field contributions at a live history

Windows and even their index types can differ between families. Only
their actual heights, activation masses and geometric coefficients are
summed. In the primary decomposition the ordinary integral in each
window can exceed the activated trial charge by a factor of two. The
unmeasured short windows instead share the slab budget.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack
noncomputable section

variable {α ι σ β Ω I F E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame
variable (A : Frame D r t Ω) [Fintype I] {J : I → Type*}
  (s : Budget.Scale) (T : Tests E) (h : A.Positive) (S : ∀ i, A.Setting (J i))

/-- Pointwise decomposition of the primary integral, with its measured
activation and omission costs. -/
inductive Primary (J₀ : Ω → ℝ) : Prop
  | families {H : Type} [Fintype H] {W : H → Type}
      [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
      (B : ∀ i, A.Windows (W i)) (height coef : H → ℝ)
      (b : ∀ i, W i → Ω → ℝ) (omitted : Ω → ℝ) (c : ℝ)
      (split : ∀ o ∈ A.ν.support, J₀ o = (∑ i, ∑ w, b i w o) + omitted o)
      (nn : ∀ o ∈ A.ν.support, ∀ i w, 0 ≤ b i w o)
      (nn' : ∀ o ∈ A.ν.support, 0 ≤ omitted o)
      (rounding : ∀ o ∈ A.ν.support, ∀ i w,
        b i w o / 2 ≤ 2 * height i * (B i).prob w * (B i).mass w o)
      (short : ∀ o ∈ A.ν.support, omitted o ≤ c * s.p (-320) * A.slab o)
      (cost : 2 * (∑ i, coef i) ≤ s.p 32)
      (factor : c ≤ s.p 1)
      (trials : ∀ i, (B i).PrimaryTest s T h S (height i) (coef i))

/-- The measured exchange cost is covered by the primary integral and
the sparse correction families. The latter only need one-sided probes. -/
inductive SparsePart (J₀ : Ω → ℝ) : Prop
  | families {H : Type} [Fintype H] {W : H → Type}
      [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
      (B : ∀ i, A.Windows (W i)) (height coef : H → ℝ)
      (cover : ∀ o ∈ A.ν.support, A.B o ≤ J₀ o + ∑ i, (B i).charge (height i) o)
      (cost : ∑ i, coef i ≤ s.p 1)
      (trials : ∀ i, (B i).SparseTest s T h S (height i) (coef i))

variable {A s T h S} {J₀ : Ω → ℝ}

theorem Primary.nonneg (P : A.Primary s T h S J₀) (o : Ω) (ho : o ∈ A.ν.support) :
    0 ≤ J₀ o := by
  cases P with
  | families B height coef b omitted c split nn nn' rounding short cost factor trials =>
    rw [split o ho]
    exact add_nonneg (sum_nonneg fun i _ => sum_nonneg fun w _ => nn o ho i w) (nn' o ho)

theorem Primary.bound (P : A.Primary s T h S J₀) (hq : T.quiet s) :
    A.ν.nav A.θ J₀ ≤ s.p (-96) * A.maximum s S + s.p (-319) * A.ν.nav A.θ A.slab := by
  cases P with
  | families B height coef b omitted c split nn nn' rounding short cost factor trials =>
    have hΛ := (A.maximum_pos s S).le
    have hpoint (o : Ω) (ho : o ∈ A.ν.support) :
        J₀ o ≤ 2 * (∑ i, (B i).charge (height i) o) + c * s.p (-320) * A.slab o := by
      rw [split o ho, mul_sum]
      exact add_le_add (sum_le_sum fun i _ => BaseField.integral_le (height i) (B i).prob
        (B i).mass (b i) (rounding o ho i)) (short o ho)
    have hA := A.ν.nav_mono h hpoint
    rw [Law.nav_add, Law.nav_mul, BaseField.nav_sum, Law.nav_mul] at hA
    refine hA.trans (add_le_add ?_ ?_)
    · apply le_trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => (trials i).bound hq) zero_le_two)
      rw [← sum_mul, ← sum_mul, ← mul_assoc, ← mul_assoc]
      have hc := mul_le_mul_of_nonneg_right cost (s.nn (-128))
      rw [s.mul] at hc
      exact mul_le_mul_of_nonneg_right hc hΛ
    · have hc := mul_le_mul_of_nonneg_right factor (s.nn (-320))
      rw [s.mul] at hc
      exact mul_le_mul_of_nonneg_right hc (A.ν.nav_nonneg h fun o _ => A.slab_nn o)

theorem SparsePart.bound (P : A.SparsePart s T h S J₀) (hq : T.quiet s) :
    A.ν.nav A.θ A.B ≤ A.ν.nav A.θ J₀ + s.p (-7) * A.maximum s S := by
  cases P with
  | families B height coef cover cost trials =>
    exact Sparse.total_pressure s A.ν A.θ A.B J₀ univ
      (fun i => (B i).charge (height i)) coef (A.maximum_pos s S).le h cover cost
      (fun i _ => (trials i).bound hq)

variable [Fintype F] [Nonempty F] [DecidableEq F] {G : Geometry D t A.p F}

/-- All three pressure estimates are consequences of the same quiet
menu and the common maximum. This intermediate lemma still takes the
three price readings at each setting as explicit arguments. -/
theorem impossible (base : A.Primary s T h S J₀) (extra : A.SparsePart s T h S J₀)
    (slabTest : A.SlabTest s T) (hq : T.quiet s)
    (hcost : ∀ i j, t.cost i j ≤ G.cost i j) (hc : A.Calibration s)
    (R : A.reference.Readings s h G) (Z : ∀ i, (S i).Readings s h G) : False :=
  Budget.no_stagnation (Allowance.combine s (A.charges s S h J₀ base.nonneg)
    (A.slab_bound S h slabTest hq) (base.bound hq) (extra.bound hq)
    (A.double_max_le s S h G R Z) (A.reserve_le s h G hcost R) (A.cap_le s h hc))

end Frame
end
end SFM.LiveProgress
