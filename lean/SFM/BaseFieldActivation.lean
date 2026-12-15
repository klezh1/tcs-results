module

public import SFM.BaseFieldExposure
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Independent activations and additive costs

The product law is needed for the comparison, although a draw from a
mixture of one-window samplers only needs its marginals. Zero and unit
marginals are allowed, as is the case of no retained windows.
-/

@[expose] public section
namespace SFM.BaseField

open Finset SlabSlack
noncomputable section

variable {W X : Type*} [Fintype W] [DecidableEq W]

def branch (p : ℝ) (a : Bool) : ℝ := if a then p else 1 - p

def activations (p : W → ℝ) (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1) : Law (W → Bool) where
  support := univ.filter fun a => (∏ w, branch (p w) (a w)) ≠ 0
  prob a := ∏ w, branch (p w) (a w)
  nonneg a _ := prod_nonneg fun w _ => by
    unfold branch
    split
    · exact (hp w).1
    · exact sub_nonneg.mpr (hp w).2
  mass := by
    rw [sum_filter_of_ne (by intro a _ h; exact h)]
    rw [← Fintype.prod_sum (fun w a => branch (p w) a)]
    simp [branch]

theorem activation_marginal (p : W → ℝ) (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1) (k : W) :
    let μ := activations p hp
    (∑ a ∈ μ.support, if a k then μ.prob a else 0) = p k := by
  let g (w : W) (a : Bool) := branch (p w) a * (if k = w then (if a then 1 else 0) else 1)
  have hg (a : W → Bool) :
      ∏ w, g w (a w) = if a k then (activations p hp).prob a else 0 := by
    unfold g
    rw [prod_mul_distrib, prod_ite_eq univ k (fun w => if a w then (1 : ℝ) else 0),
      ite_eq_left (mem_univ k)]
    cases a k <;> simp [activations]
  have hs (w : W) : (∑ a, g w a) = if k = w then p w else 1 := by
    by_cases hw : k = w <;> simp [g, branch, hw]
  change (∑ a ∈ (activations p hp).support, if a k then (activations p hp).prob a else 0) = _
  have hw : ∀ a ∈ (univ : Finset (W → Bool)), a ∉ (activations p hp).support →
      (if a k then (activations p hp).prob a else 0) = 0 := by
    intro a ha hn
    have hz : (activations p hp).prob a = 0 := by
      by_contra hz
      exact hn (mem_filter.mpr ⟨ha,hz⟩)
    rw [hz,ite_self]
  rw [sum_subset (subset_univ _) hw]
  simp_rw [← hg]
  rw [← Fintype.prod_sum g]
  simp only [hs, prod_ite_eq, mem_univ, ite_true]

/-- A zero-probability window never appears in an allowed activation pattern. -/
theorem activation_positive (p : W → ℝ) (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1)
    {a : W → Bool} (ha : a ∈ (activations p hp).support) (k : W) (hk : a k = true) :
    0 < p k := by
  refine lt_of_le_of_ne (hp k).1 fun he => (mem_filter.mp ha).2 ?_
  exact prod_eq_zero (mem_univ k) (by simp [branch,hk,← he])

omit [DecidableEq W] in
/-- A formula for any activation law with the prescribed marginals. -/
theorem activation_sum (μ : Law (W → Bool)) (p : W → ℝ)
    (hm : ∀ w, (∑ a ∈ μ.support, if a w then μ.prob a else 0) = p w) (z : W → ℝ) :
    μ.mean (fun a => ∑ w, if a w then z w else 0) = ∑ w, p w * z w := by
  unfold Law.mean
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← hm w, sum_mul]
  simp only [ite_mul, mul_ite, mul_zero, zero_mul]

omit [DecidableEq W] in
/-- The average of a vector obtained by replacing disjoint blocks. -/
theorem activation_vector (μ : Law (W → Bool)) (p : W → ℝ)
    (hm : ∀ w, (∑ a ∈ μ.support, if a w then μ.prob a else 0) = p w)
    (g : X → ℝ) (change : W → X → ℝ) (b : (W → Bool) → X → ℝ)
    (h : ∀ a ∈ μ.support, ∀ x, b a x = g x + ∑ w, if a w then change w x else 0)
    (x : X) : μ.mean (fun a => b a x) - g x = ∑ w, p w * change w x := by
  have he : μ.mean (fun a => b a x) =
      μ.mean (fun a => g x + ∑ w, if a w then change w x else 0) :=
    sum_congr rfl fun a ha => congrArg (μ.prob a * ·) (h a ha x)
  rw [he, Law.mean_add, Law.mean_const, activation_sum μ p hm (fun w => change w x)]
  ring

omit [DecidableEq W] in
theorem activation_loss (μ : Law (W → Bool)) (p : W → ℝ)
    (hm : ∀ w, (∑ a ∈ μ.support, if a w then μ.prob a else 0) = p w)
    (z : W → ℝ) (loss : (W → Bool) → ℝ)
    (h : ∀ a ∈ μ.support, loss a ≤ ∑ w, if a w then z w else 0) :
    μ.mean loss ≤ ∑ w, p w * z w :=
  (μ.mono h).trans_eq (activation_sum μ p hm z)

end
end SFM.BaseField
