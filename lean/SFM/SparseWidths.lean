module
public import SFM.SparseFold
public import SFM.Discrete.Comparison
import Mathlib.Tactic.Positivity

/-!
# The width left after stopping the sparse folds

The active quotient need not contain every label of a support. Its
representative map enters only through the direct-edge bound. On a
short pair the direct length is dominated by the base. On the other
pairs the stopping span itself is small enough.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Budget BaseField EpochCounts Layers Widths
noncomputable section

variable {χ ι : Type*} {s : Scale} {a β T r ζ : ℝ} {E : Finset χ}
  {he : E.Nonempty} {l : χ → χ → ℝ} {lift : ι ↪ χ}
  {q w : ι → ℝ} {raw : ι → ι → ℝ}

def basal (s : Scale) (w q : ι → ℝ) (raw : ι → ι → ℝ) (i j : ι) :=
  birthMetric s (w i) (w j) (raw i j) (q i - q j)

/-- Only distances between distinct representatives need the lower
bound. The direct upper bound is before the exterior shortcut. -/
structure Live (s : Scale) (lift : ι ↪ χ) (q w : ι → ℝ) (raw : ι → ι → ℝ)
    (l : χ → χ → ℝ) (r : ℝ) : Prop where
  coeff : ∀ i, 0 ≤ w i
  raw_nn : ∀ i j, 0 ≤ raw i j
  raw_le : ∀ i j, raw i j ≤ 1
  distinct : ∀ i j, i ≠ j → s.p (-32000064) ≤ raw i j
  direct : ∀ i j, l (lift i) (lift j) ≤ r * raw i j + |q i - q j| / 16

theorem Span.below (hs : Span s r a T) (hβ : s.p (-1) ≤ β) :
    T ≤ β * baseFloor s r := by
  have h0 := (s.positive _).trans_le hβ
  have hh := mul_le_mul_of_nonneg_right hβ (s.nn 2)
  rw [s.mul] at hh
  have h1 := (s.mono (show (0 : ℤ) ≤ -1+2 by decide)).trans hh
  rw [s.pzero] at h1
  have h2 := mul_le_mul_of_nonneg_left (room s r) h0.le
  linarith only [hs.cap_max, h2, mul_le_mul_of_nonneg_right h1 (target_pos s r).le,
    target_pos s r]

theorem Tick.below (hz : Tick s ζ) (hβ : s.p (-1) ≤ β) {D : ℝ}
    (hd : s.p (-32000320) ≤ D) : 2 * ζ ≤ β * D := by
  have h0 := (s.positive _).trans_le hβ
  have hh := mul_le_mul hβ hd (s.nn _) h0.le
  rw [s.mul] at hh
  linarith only [hz.upper, hh, s.step_le (show (-32000384 : ℤ) < -1 + -32000320 by decide),
    s.nn (-32000384)]

namespace Live

variable (h : Live s lift q w raw l r)
include h

theorem nonneg (i j : ι) : 0 ≤ basal s w q raw i j :=
  (div_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 16)).trans
    (metric_lower s (h.coeff i) (h.coeff j) (h.raw_nn i j) (h.raw_le i j)).2.2

theorem floor (i j : ι) (hij : i ≠ j) : s.p (-32000320) ≤ basal s w q raw i j :=
  (discount_floor s (h.distinct i j hij)).trans
    (metric_lower s (h.coeff i) (h.coeff j) (h.raw_nn i j) (h.raw_le i j)).1

theorem stopped (hs : Span s r a T) (hz : Tick s ζ)
    (hβ : s.p (-1) ≤ β) (ha : 4*a ≤ β)
    {y : ι → ℝ} (hsmall : ∀ i j, |y i - y j| ≤ T)
    (hlip : ∀ i j, |y i - y j| ≤ 2*a*contract E he l (lift i) (lift j) + ζ)
    (i j : ι) : |y i - y j| ≤ β * basal s w q raw i j := by
  have hp := (s.positive _).trans_le hβ
  by_cases hij : i = j
  · subst j
    rw [sub_self, abs_zero]
    exact mul_nonneg hp.le (h.nonneg i i)
  have hm := (contract_le he l (lift i) (lift j)).trans (h.direct i j)
  rcases pair_alt s (h.coeff i) (h.coeff j) (h.distinct i j hij) hm with hc | hf
  · have hb := hz.below hβ (h.floor i j hij)
    have hc' : 4 * a * contract E he l (lift i) (lift j) ≤ β * basal s w q raw i j :=
      (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) hs.slope_pos.le)).trans
        (mul_le_mul_of_nonneg_right ha (h.nonneg i j))
    linarith only [hb, hc', hlip i j]
  · exact (hsmall i j).trans ((hs.below hβ).trans (mul_le_mul_of_nonneg_left hf hp.le))

end Live

theorem Fold.stopped {n j : ℕ} {ε : ℝ} {x : χ → ℝ}
    (f : Fold E he l a ε ζ (n+j) x) (lift : ι ↪ χ)
    (i u : ι) :
    |field ε ζ (n+j) x j (lift i) - field ε ζ (n+j) x j (lift u)| ≤ span ζ n := by
  have hr := f.range_at (show j ≤ n+j by omega)
  simp only [Nat.add_sub_cancel] at hr
  rw [abs_le]
  constructor <;> linarith only [hr (lift i), hr (lift u)]

/-- The scale used by the discrete comparison theorem for the
existing base list. -/
def beta (C : ℝ) (m : ℕ) := (128 * C * (m : ℝ)^3)⁻¹

variable {Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z]
  [Nonempty Z] {f : Finset ι → ℝ} {C : ℝ} {n j : ℕ} {ε : ℝ} {x : χ → ℝ}

theorem stopped_width (h : Live s lift q w raw l r)
    (hs : Span s r a (span ζ n)) (hz : Tick s ζ)
    (fold : Fold E he l a ε ζ (n+j) x) (hf : IsSubmodular f) (hzero : f ∅ = 0)
    (z : Z → ι → ℝ) (hc : 1 ≤ C)
    (hsep : ∀ i u, basal s w q raw i u ≤
      C * univ.sup' univ_nonempty (fun t => |z t i - z t u|))
    (hβ : s.p (-1) ≤ beta C (Fintype.card Z)) (ha : 4*a ≤ beta C (Fintype.card Z)) :
    centeredWidth f q (field ε ζ (n+j) x j ∘ lift) ≤
      ∑ t, centeredWidth f q (z t) := by
  have hu := h.stopped hs hz hβ ha (y := field ε ζ (n+j) x j ∘ lift)
    (fold.stopped lift) (fun i u => fold.lip_at (by omega) (lift i) (lift u))
  refine (Discrete.comparison hf hzero q _ z _ hc hsep hu).trans ?_
  have hn : (1 : ℝ) ≤ Fintype.card Z := by
    exact_mod_cast (show 1 ≤ Fintype.card Z from Fintype.card_pos)
  exact div_le_self (sum_nonneg fun _ _ => Lovasz.width_nonneg hf hzero _ _) hn

end
end SFM.Sparse
