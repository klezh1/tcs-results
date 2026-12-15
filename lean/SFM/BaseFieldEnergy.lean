module

public import SFM.BaseFieldSelection
public import SFM.FoldsWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The finite threshold and grid comparison laws

A common grid shift is enough for all the signed fields. The factor
multiplying the residual sum is the mesh period. Averaging it over a
uniform phase gives exactly the weighted integral on the finer grid.
The comparison applies to any assignment of cells to their phases.
-/

@[expose] public section
namespace SFM.BaseField
open Finset SlabSlack Folds Widths
noncomputable section

variable {X Y : Type*} {m : ℕ} {R : Finset ℝ} {a b u : ℝ}

/-- A finite law for the comparison threshold on `(a,b]`. -/
def thresholdLaw (ha : a ∈ R) (hb : b ∈ R) (hab : a < b) : Law ℝ where
  support := R.filter (fun t => a < t ∧ t ≤ b)
  prob t := levelGap R t / (b - a)
  nonneg t _ := div_nonneg (levelGap_nonneg _ _) (sub_nonneg.mpr hab.le)
  mass := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_levelGap ha hb hab.le]
    exact mul_inv_cancel₀ (sub_pos.mpr hab).ne'

theorem threshold_mean (ha : a ∈ R) (hb : b ∈ R) (hab : a < b) (E : ℝ → ℝ) :
    (thresholdLaw ha hb hab).mean (fun t => (b - a) * E t) = sweep R a b E := by
  refine sum_congr rfl fun t _ => ?_
  change levelGap R t / (b - a) * ((b - a) * E t) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']

/-- Product of two finite comparison laws. -/
def joint (μ : Law X) (ν : Law Y) : Law (X × Y) where
  support := μ.support ×ˢ ν.support
  prob t := μ.prob t.1 * ν.prob t.2
  nonneg t ht := mul_nonneg (μ.nonneg _ (mem_product.mp ht).1)
    (ν.nonneg _ (mem_product.mp ht).2)
  mass := by
    rw [sum_product]
    simp only [← mul_sum, ν.mass, mul_one, μ.mass]

theorem joint_left (μ : Law X) (ν : Law Y) (f : X → ℝ) :
    (joint μ ν).mean (fun t => f t.1) = μ.mean f := by
  simp only [Law.mean, joint, sum_product, ← sum_mul, ← mul_sum, ν.mass, mul_one]

theorem joint_right (μ : Law X) (ν : Law Y) (g : Y → ℝ) :
    (joint μ ν).mean (fun t => g t.2) = ν.mean g := by
  simp only [Law.mean, joint, sum_product, mul_assoc, ← mul_sum, ← sum_mul, μ.mass, one_mul]

/-- A common random choice of one of the shifts. -/
def shifts (hm : 0 < m) : Law (Fin m) where
  support := univ
  prob _ := 1 / m
  nonneg _ _ := by positivity
  mass := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_self (Nat.cast_pos.mpr hm).ne']

/-- Each fine-grid endpoint belongs to one shift. The same shift can be
used even when different fields have different cell-to-shift maps. -/
def shifted (R : Finset ℝ) (a b u : ℝ) (phase : ℝ → Fin m) (E : ℝ → ℝ) (j : Fin m) :=
  u * ∑ t ∈ R with a < t ∧ t ≤ b, if j = phase t then E t else 0

theorem shifted_mean (hm : 0 < m) (phase : ℝ → Fin m) (E : ℝ → ℝ)
    (hu : ∀ t ∈ R, a < t → t ≤ b → levelGap R t = u / m) :
    (shifts hm).mean (shifted R a b u phase E) = sweep R a b E := by
  simp only [Law.mean, shifts, shifted, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨htR, hat, htb⟩ := mem_filter.mp ht
  rw [hu t htR hat htb]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

variable {α Z : Type*} [Fintype α] {f : Finset α → ℝ} {g q φ : α → ℝ}

theorem energy_nonnegative (hg : IsBase f g) (q φ : α → ℝ) (t : ℝ) :
    0 ≤ energy f g q φ t :=
  add_nonneg (residual_nonneg hg _) (residual_nonneg hg _)

variable [DecidableEq α]

theorem profile_energy (hg : IsBase f g) (q φ : α → ℝ) (t : ℝ) :
    profile f q φ t ≤ energy f g q φ t := by
  rw [profile, ← gap_residual f g, gap, energy]
  exact (sub_le_self _ (residual_nonneg hg _)).trans (sub_le_self _ (residual_nonneg hg _))

theorem sweep_profile_le (hg : IsBase f g) (q φ : α → ℝ) (R : Finset ℝ) (a b : ℝ) :
    sweep R a b (profile f q φ) ≤ sweep R a b (energy f g q φ) :=
  sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (profile_energy hg q φ t) (levelGap_nonneg _ _)

variable [Fintype Z]

/-- The ordinary mesh contribution at fixed phase. -/
def gridEnergy (f : Finset α → ℝ) (g q : α → ℝ) (z : Z → α → ℝ)
    (R : Finset ℝ) (a b u : ℝ) (phase : Z → ℝ → Fin m) (j : Fin m) :=
  ∑ i, shifted R a b u (phase i) (energy f g q (z i)) j

omit [DecidableEq α] in
theorem grid_nonnegative (hg : IsBase f g) (z : Z → α → ℝ) (hu : 0 ≤ u)
    (phase : Z → ℝ → Fin m) (j : Fin m) : 0 ≤ gridEnergy f g q z R a b u phase j := by
  refine sum_nonneg fun i _ => mul_nonneg hu (sum_nonneg fun t _ => ?_)
  split
  · exact energy_nonnegative hg q (z i) t
  · exact le_rfl

theorem grid_mean (he : f ∅ = 0) (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i)
    (hm : 0 < m) (z : Z → α → ℝ) (hgri : ∀ i, Grid R q (z i))
    (hu : ∀ t ∈ R, a < t → t ≤ b → levelGap R t = u / m)
    (phase : Z → ℝ → Fin m) :
    (shifts hm).mean (gridEnergy f g q z R a b u phase) ≤ ∑ i, centeredWidth f q (z i) := by
  unfold gridEnergy Law.mean
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  exact (shifted_mean hm (phase i) (energy f g q (z i)) hu).le.trans
    (window_energy he hg hq (hgri i) a b)

/-- The entire trial distribution before selection of an accepted index.
The profile is positive precisely on the branch on which sampling is needed. -/
def primary (hf : IsSubmodular f) (q φ : α → ℝ) (ha : a ∈ R) (hb : b ∈ R)
    (hab : a < b) (hm : 0 < m) (hpos : 0 < sweep R a b (profile f q φ)) :
    Profile (ℝ × Fin m) where
  μ := joint (thresholdLaw ha hb hab) (shifts hm)
  h := b - a
  pos := sub_pos.mpr hab
  H x := profile f q φ x.1
  nonneg _ _ := gap_nonneg hf _ _
  b := sweep R a b (profile f q φ)
  integral := (joint_left _ _ (fun t => (b - a) * profile f q φ t)).trans
    (threshold_mean ha hb hab _)
  positive := hpos

theorem primary_covers (hf : IsSubmodular f) (q φ : α → ℝ) (ha : a ∈ R) (hb : b ∈ R)
    (hab : a < b) (hm : 0 < m) (hpos : 0 < sweep R a b (profile f q φ))
    {d : ℕ} (hpiece : ∀ t ∈ R, a < t → t ≤ b → 2 * (b - a) ≤ 2 ^ d * levelGap R t) :
    (primary hf q φ ha hb hab hm hpos).Covers d := by
  let T (x : ℝ × Fin m) := ({x.1} : Finset ℝ) ×ˢ (univ : Finset (Fin m))
  apply Profile.covers_of_pieces _ (T := T)
  · intro x hx y hy
    change x ∈ (thresholdLaw ha hb hab).support ×ˢ (shifts hm).support at hx
    change y ∈ ({x.1} : Finset ℝ) ×ˢ (univ : Finset (Fin m)) at hy
    have he := mem_singleton.mp (mem_product.mp hy).1
    exact mem_product.mpr ⟨he.symm ▸ (mem_product.mp hx).1, mem_univ _⟩
  · intro x _ y hy
    change y ∈ ({x.1} : Finset ℝ) ×ˢ (univ : Finset (Fin m)) at hy
    exact congrArg (profile f q φ) (mem_singleton.mp (mem_product.mp hy).1)
  · intro x hx
    change x ∈ (R.filter (fun t => a < t ∧ t ≤ b)) ×ˢ (univ : Finset (Fin m)) at hx
    obtain ⟨ht, hlt, hle⟩ := mem_filter.mp (mem_product.mp hx).1
    have hgap := hpiece _ ht hlt hle
    change 2 ≤ 2 ^ d * ∑ y ∈ T x,
      (thresholdLaw ha hb hab).prob y.1 * (shifts hm).prob y.2
    unfold T
    rw [sum_product, sum_singleton]
    change 2 ≤ 2 ^ d * ∑ j ∈ (shifts hm).support,
      (thresholdLaw ha hb hab).prob x.1 * (shifts hm).prob j
    rw [← mul_sum, (shifts hm).mass, mul_one]
    change 2 ≤ 2 ^ d * (levelGap R x.1 / (b - a))
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (sub_pos.mpr hab)).mpr hgap

end
end SFM.BaseField
