module

public import SFM.Discrete.Comparison
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Testing bases and moving the center

For a zero-total vector, the dual transport value is attained on a compact
set of potentials after subtracting one coordinate. The estimates below
use that dual description directly. They do not require linear programming
duality or a particular choice of optimizing base.
-/

@[expose] public section

namespace SFM.Transport

open Finset Widths Lovasz

noncomputable section

variable {α : Type*} [Fintype α]

/-- Scores of all potentials with the prescribed pairwise bounds. -/
def scores (D : α → α → ℝ) (p : α → ℝ) : Set ℝ :=
  {r | ∃ z : α → ℝ, (∀ i j, |z i - z j| ≤ D i j) ∧ r = ∑ i, z i * p i}

/-- Dual transport value, used on vectors of total zero. -/
def W (D : α → α → ℝ) (p : α → ℝ) : ℝ := sSup (scores D p)

/-- Loss in the prescribed score of a base. -/
def loss (f : Finset α → ℝ) (q y : α → ℝ) : ℝ := lovasz f q - ∑ i, q i * y i

variable {D : α → α → ℝ} {p r u : α → ℝ}

private theorem normalize (hp : ∑ i, p i = 0) (z : α → ℝ) (c : ℝ) :
    ∑ i, (z i - c) * p i = ∑ i, z i * p i := by
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hp, mul_zero, sub_zero]

/-- A constant shift puts any feasible potential inside a fixed compact box
without changing its objective. This includes an empty ground set. -/
theorem W_isGreatest (hD : ∀ i j, 0 ≤ D i j) (hp : ∑ i, p i = 0) :
    IsGreatest (scores D p) (W D p) := by
  suffices h : ∃ a : ℝ, IsGreatest (scores D p) a by
    obtain ⟨a, ha⟩ := h
    rw [W, ha.csSup_eq]
    exact ha
  rcases isEmpty_or_nonempty α with hempty | hneα
  · refine ⟨0, ⟨0, fun i => isEmptyElim i, by simp⟩, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    simp
  let o := Classical.choice hneα
  let S := {z : α → ℝ | ∀ i j, |z i - z j| ≤ D i j}
  let B := Set.Icc (fun i => -D i o) (fun i => D i o)
  have hclosed : IsClosed S := by
    unfold S
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact isClosed_le ((continuous_apply i).sub (continuous_apply j)).abs continuous_const
  have hcompact : IsCompact (B ∩ S) := isCompact_Icc.inter_right hclosed
  have hne : (B ∩ S).Nonempty :=
    ⟨0, ⟨fun i => neg_nonpos.mpr (hD i o), fun i => hD i o⟩, by simp [S, hD]⟩
  have hcont : Continuous (fun z : α → ℝ => ∑ i, z i * p i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn hne hcont.continuousOn
  refine ⟨_, ⟨z, hz.2, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hm : (fun i => w i - w o) ∈ B ∩ S := by
    refine ⟨⟨fun i => (abs_le.mp (hw i o)).1, fun i => (abs_le.mp (hw i o)).2⟩, ?_⟩
    intro i j
    rw [sub_sub_sub_cancel_right]
    exact hw i j
  rw [← normalize hp w (w o)]
  exact hmax hm

theorem dot_le_W (hD : ∀ i j, 0 ≤ D i j) (hp : ∑ i, p i = 0)
    (hu : ∀ i j, |u i - u j| ≤ D i j) : ∑ i, u i * p i ≤ W D p :=
  (W_isGreatest hD hp).2 ⟨u, hu, rfl⟩

theorem W_nonneg (hD : ∀ i j, 0 ≤ D i j) (hp : ∑ i, p i = 0) : 0 ≤ W D p := by
  simpa using dot_le_W (u := 0) hD hp (by simp [hD])

/-- Scaling a feasible potential also covers the case of zero allowed slope. -/
theorem dot_le_mul_W (hD : ∀ i j, 0 ≤ D i j) (hp : ∑ i, p i = 0)
    {a : ℝ} (ha : 0 ≤ a) (hu : ∀ i j, |u i - u j| ≤ a * D i j) :
    ∑ i, u i * p i ≤ a * W D p := by
  rcases ha.eq_or_lt with ha0 | hap
  · subst a
    rw [zero_mul]
    rcases isEmpty_or_nonempty α with hempty | hneα
    · simp
    let o := Classical.choice hneα
    have hconst (i : α) : u i - u o = 0 := abs_nonpos_iff.mp (by simpa using hu i o)
    rw [← normalize hp u (u o)]
    simp [hconst]
  · have htest (i j : α) : |a⁻¹ * u i - a⁻¹ * u j| ≤ D i j := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr ha)]
      exact (mul_le_mul_of_nonneg_left (hu i j) (inv_nonneg.mpr ha)).trans_eq
        (inv_mul_cancel_left₀ hap.ne' _)
    have h := dot_le_W (u := fun i => a⁻¹ * u i) hD hp htest
    simp_rw [mul_assoc, ← mul_sum] at h
    exact (mul_inv_cancel_left₀ hap.ne' _).symm.le.trans (mul_le_mul_of_nonneg_left h ha)

/-- Triangle inequality in the form needed for two displacements from the same base. -/
theorem W_sub_le_add (hD : ∀ i j, 0 ≤ D i j) (hp : ∑ i, p i = 0)
    (hr : ∑ i, r i = 0) : W D (p - r) ≤ W D p + W D r := by
  have hpr : ∑ i, (p - r) i = 0 := by
    simp only [Pi.sub_apply, sum_sub_distrib, hp, hr, sub_zero]
  obtain ⟨z, hz, hmax⟩ := (W_isGreatest hD hpr).1
  have hn (i j : α) : |-z i - -z j| ≤ D i j := by
    rw [neg_sub_neg, abs_sub_comm]
    exact hz i j
  have h := add_le_add (dot_le_W hD hp hz) (dot_le_W (u := fun i => -z i) hD hr hn)
  rw [hmax]
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
  simpa only [neg_mul, sum_neg_distrib, sub_eq_add_neg] using h

/-! ### Consequences of a bound on centered widths -/

variable {f : Finset α → ℝ} {q g x y : α → ℝ} {a β B : ℝ}

private theorem sum_difference (hx : IsBase f x) (hy : IsBase f y) :
    ∑ i, (x - y) i = 0 := by
  simp only [Pi.sub_apply, sum_sub_distrib, hx.2, hy.2, sub_self]

variable [DecidableEq α]

/-- Test a base against every feasible perturbation in the comparison radius. -/
theorem test_of_width (hD : ∀ i j, 0 ≤ D i j)
    (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i) (hy : IsBase f y)
    (hβ : 0 ≤ β)
    (hwidth : ∀ w : α → ℝ, (∀ i j, |w i - w j| ≤ β * D i j) → centeredWidth f q w ≤ B) :
    β * W D (y - g) ≤ B + loss f q y := by
  obtain ⟨z, hz, hmax⟩ := (W_isGreatest hD (sum_difference hy hg)).1
  have hscaled (i j : α) : |(β • z) i - (β • z) j| ≤ β * D i j := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (hz i j) hβ
  have hres := (residual_le_width hg hq _).trans (hwidth _ hscaled)
  have hbase := dot_le_lovasz hy (q + β • z)
  rw [hmax, loss]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, add_mul,
    sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at hres hbase ⊢
  linarith only [hres, hbase, hq]

/-- Any maximizing base at a nearby center has small old loss. The new
transport estimate holds for all bases, even if the maximizer is not unique. -/
theorem shift_of_width (hD : ∀ i j, 0 ≤ D i j)
    (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i)
    (hx : IsBase f x) (hxq : lovasz f (q + u) = ∑ i, (q + u) i * x i) (hy : IsBase f y)
    (hβ : 0 ≤ β) (ha : 0 ≤ a) (haβ : a ≤ β / 4)
    (hu : ∀ i j, |u i - u j| ≤ a * D i j)
    (hwidth : ∀ w : α → ℝ, (∀ i j, |w i - w j| ≤ β * D i j) → centeredWidth f q w ≤ B) :
    loss f q x ≤ a * W D (x - g) ∧
      β * W D (x - g) ≤ 2 * B ∧
      (β - a) * W D (y - x) ≤ 4 * B + loss f (q + u) y := by
  have hnear : loss f q x ≤ a * W D (x - g) := by
    apply le_trans _ (dot_le_mul_W hD (sum_difference hx hg) ha hu)
    have hbase := dot_le_lovasz hg (q + u)
    rw [hxq] at hbase
    rw [loss, hq]
    simp only [Pi.add_apply, Pi.sub_apply, mul_sub, add_mul, sum_add_distrib,
      sum_sub_distrib] at hbase ⊢
    linarith only [hbase]
  have htest := test_of_width hD hg hq hx hβ hwidth
  have hW := W_nonneg hD (sum_difference hx hg)
  have hsmall := mul_le_mul_of_nonneg_right haβ hW
  have hcost : β * W D (x - g) ≤ 2 * B := by
    linarith only [htest, hnear, hsmall, mul_nonneg hβ hW]
  have hlink : loss f q y ≤ loss f q x + loss f (q + u) y + a * W D (y - x) := by
    have heq : loss f q y = loss f q x + loss f (q + u) y + ∑ i, u i * (y - x) i := by
      unfold loss
      rw [hxq]
      simp only [Pi.add_apply, Pi.sub_apply, mul_sub, add_mul, sum_add_distrib,
        sum_sub_distrib]
      ring
    exact heq.le.trans (add_le_add le_rfl (dot_le_mul_W hD (sum_difference hy hx) ha hu))
  have htri := W_sub_le_add hD (sum_difference hy hg) (sum_difference hx hg)
  rw [sub_sub_sub_cancel_right] at htri
  refine ⟨hnear, hcost, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left htri hβ, test_of_width hD hg hq hy hβ hwidth,
    hlink, hnear, hcost, hsmall, mul_nonneg hβ hW]

/-! ### Applying the unconditional discrete comparison -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {C : ℝ}

private theorem width_budget (hf : IsSubmodular f) (he : f ∅ = 0)
    (q : α → ℝ) (v : ι → α → ℝ) (hD : ∀ i j, 0 ≤ D i j) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹)
    (w : α → ℝ) (hw : ∀ i j, |w i - w j| ≤ β * D i j) :
    centeredWidth f q w ≤ ∑ a, centeredWidth f q (v a) := by
  apply (Discrete.comparison hf he q w v D hC hdom (fun i j =>
    (hw i j).trans (mul_le_mul_of_nonneg_right hrad (hD i j)))).trans
  exact div_le_self (sum_nonneg fun _ _ => width_nonneg hf he _ _)
    (Nat.one_le_cast.mpr Fintype.card_pos)

/-- The transport test at any radius allowed by the finite comparison. -/
theorem test (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i) (hy : IsBase f y)
    (v : ι → α → ℝ) (hD : ∀ i j, 0 ≤ D i j) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hβ : 0 ≤ β) (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹) :
    β * W D (y - g) ≤ (∑ a, centeredWidth f q (v a)) + loss f q y :=
  test_of_width hD hg hq hy hβ (width_budget hf he q v hD hC hdom hrad)

/-- The three shifted-center estimates with the measured total budget.
No triangle inequality for the input distances or upper control of field
differences is used. -/
theorem shift (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i)
    (hx : IsBase f x) (hxq : lovasz f (q + u) = ∑ i, (q + u) i * x i) (hy : IsBase f y)
    (v : ι → α → ℝ) (hD : ∀ i j, 0 ≤ D i j) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hβ : 0 ≤ β) (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹)
    (ha : 0 ≤ a) (haβ : a ≤ β / 4) (hu : ∀ i j, |u i - u j| ≤ a * D i j) :
    loss f q x ≤ a * W D (x - g) ∧
      β * W D (x - g) ≤ 2 * (∑ b, centeredWidth f q (v b)) ∧
      (β - a) * W D (y - x) ≤ 4 * (∑ b, centeredWidth f q (v b)) + loss f (q + u) y :=
  shift_of_width hD hg hq hx hxq hy hβ ha haβ hu (width_budget hf he q v hD hC hdom hrad)

end

end SFM.Transport
