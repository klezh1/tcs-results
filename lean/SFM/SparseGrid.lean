module
public import SFM.SparseHeights
public import SFM.BaseFieldSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sparse stopping spans on the common lattice

The first dyadic multiple reaching the target needs at most clog₂(n²)
doublings. A single plateau fraction works for the entire grid of
heights, independent of all subsequent field corrections.
-/

@[expose] public section
namespace SFM.Sparse
open Budget BaseField
noncomputable section

variable {n m d : ℕ} {s : Scale} {r a T ε ζ : ℝ}

structure Tick (s : Scale) (ζ : ℝ) : Prop where
  lower : s.p (-32000384) ≤ ζ
  upper : ζ ≤ 2 * s.p (-32000384)

theorem Tick.pos (h : Tick s ζ) : 0 < ζ := (s.positive _).trans_le h.lower

theorem Tick.choose (h : Tick s ζ) (r : ℝ) (hn : s.n = n)
    (hr : r ≤ 8) (ha : s.p (-2) ≤ a) (ha' : a ≤ 1) :
    ∃ d : ℕ, d ≤ Nat.clog 2 (n^2) ∧ Span s r a (span ζ d) := by
  have hlim : (s.n : ℝ)^2 ≤ (2 : ℝ)^(Nat.clog 2 (n^2)) := by
    rw [hn]
    exact_mod_cast Nat.le_pow_clog (show 1 < 2 by decide) (n^2)
  have hn' : s.p 64000000 = s.n ^ 2 := by rw [sq, ← s.unit, s.mul]; rfl
  have hh := mul_le_mul (hn'.le.trans hlim) h.lower (s.nn _) (by positivity)
  rw [s.mul] at hh
  have hlast : stopTarget s r ≤ span ζ (Nat.clog 2 (n^2)) := by
    apply le_trans _ hh
    unfold stopTarget
    split <;> apply s.mono <;> decide
  have hgood : ∃ d : ℕ, stopTarget s r ≤ span ζ d := ⟨_, hlast⟩
  refine ⟨Nat.find hgood, Nat.find_min' hgood hlast,
    hr, ha, ha', Nat.find_spec hgood, ?_⟩
  cases hd : Nat.find hgood with
  | zero =>
    rw [span_zero]
    exact h.upper.trans (mul_le_mul_of_nonneg_left
      ((s.mono (show (-32000384 : ℤ) ≤ -32000352 by decide)).trans (target_min s r))
      zero_le_two)
  | succ d =>
    have hh' := lt_of_not_ge (Nat.find_min hgood (m := d) (by omega))
    rw [span_succ]
    exact mul_le_mul_of_nonneg_left hh'.le zero_le_two

theorem Tick.fine (h : Tick s ζ) (hs : Span s r a T) {L : ℝ} (hL : 0 < L)
    (hL' : 1024 * L ≤ s.p 1) : ζ ≤ T / (8192 * L) := by
  have hd := mul_le_mul h.upper hL' (by positivity : 0 ≤ 1024*L)
    (mul_nonneg zero_le_two (s.nn _))
  rw [mul_assoc, s.mul] at hd
  have hf := (s.step_le (show (-32000384 : ℤ) + 1 < -32000352 by decide)).trans
    ((target_min s r).trans hs.cap_min)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hd, hf, hs.cap_pos]

/-- n counts the public size used for powers, m the number of labels
on which the distance coordinates are constructed. -/
structure Grid (s : Scale) (n m : ℕ) (r a ε ζ : ℝ) (d : ℕ) : Prop where
  size : s.n = n
  span : Span s r a (BaseField.span ζ d)
  tick : Tick s ζ
  levels_le : 1024 * (levels m : ℝ) ≤ s.p 1
  positive : 0 < ε
  narrow : ε ≤ 1 / (8192 * (levels m : ℝ))
  stretch : ((d + Nat.clog 2 (n^2) : ℕ) : ℝ) * ε ≤ 1 / 2

namespace Grid

def fraction (n m : ℕ) : ℝ :=
  1 / (8192 * (levels m : ℝ) + 4 * (Nat.clog 2 (n^2) : ℝ))

theorem choose (h : Tick s ζ) (r : ℝ) (hn : s.n = n)
    (hr : r ≤ 8) (ha : s.p (-2) ≤ a) (ha' : a ≤ 1)
    (hpoly : 1024 * (levels m : ℝ) ≤ s.p 1) :
    ∃ d : ℕ, d ≤ Nat.clog 2 (n^2) ∧ Grid s n m r a (fraction n m) ζ d := by
  obtain ⟨d, hd, hs⟩ := h.choose r hn hr ha ha'
  have hp : (0 : ℝ) < levels m := by exact_mod_cast levels_pos _
  refine ⟨d, hd, hn, hs, h, hpoly, ?_, ?_, ?_⟩
  · unfold fraction
    positivity
  · exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (by positivity))
  · rw [fraction, ← mul_div_assoc, div_le_iff₀ (by positivity), Nat.cast_add]
    have hd' : (d : ℝ) ≤ Nat.clog 2 (n^2) := by exact_mod_cast hd
    linarith only [hd', hp]

variable (g : Grid s n m r a ε ζ d)
include g

theorem lt_one : ε < 1 := by
  have hp : (1 : ℝ) ≤ levels m := by exact_mod_cast (show 1 ≤ levels m from levels_pos _)
  apply g.narrow.trans_lt
  rw [div_lt_one (by positivity)]
  linarith only [hp]

theorem small (j : HeightIndex n) : ((d + j.val : ℕ) : ℝ) * ε ≤ 1/2 :=
  le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _)) g.positive.le) g.stretch

theorem identity (j : ℕ) :
    a * height a (BaseField.span ζ d) j = BaseField.span ζ (d+j) := by
  rw [height_span g.span.slope_pos, BaseField.span, BaseField.span, pow_add]
  ring

theorem fine (j : ℕ) : ζ ≤ BaseField.span ζ (d+j) / (8192 * (levels m : ℝ)) := by
  have hp : (0 : ℝ) < levels m := by exact_mod_cast levels_pos _
  refine (g.tick.fine g.span hp g.levels_le).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [← g.identity j, height_span g.span.slope_pos]
  exact le_mul_of_one_le_left g.span.cap_pos.le (one_le_pow₀ (by norm_num))

end Grid

end
end SFM.Sparse
