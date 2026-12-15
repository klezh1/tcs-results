module

public import SFM.SparseSeparation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Deterministic transition windows for primary fields

Split the clipped range into a short list of bins. In each bin use a
least populated open slot of the required transition length. Each
witness gap contains a whole bin with room at both ends, and the slots
in a bin are disjoint. This replaces the random choice of ramps by
finite search.
-/

@[expose] public section
namespace SFM.BaseField
open Finset
noncomputable section

variable {α : Type*} {x y A a D t w : ℝ} {m r : ℕ}

def ramp (a A t x : ℝ) := min a (max 0 (A * (x-t)))

theorem ramp_bounds (ha : 0 ≤ a) (A t x : ℝ) :
    0 ≤ ramp a A t x ∧ ramp a A t x ≤ a :=
  ⟨le_min ha (le_max_left _ _), min_le_left _ _⟩

theorem ramp_left (ha : 0 ≤ a) (hA : 0 ≤ A) (hx : x ≤ t) : ramp a A t x = 0 := by
  rw [ramp, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr hx)),
    min_eq_right ha]

theorem ramp_right (hA : 0 < A) (hx : t + a / A ≤ x) : ramp a A t x = a := by
  exact min_eq_left (((div_le_iff₀ hA).mp
    (show a / A ≤ x - t by linarith)).trans ((mul_comm _ _).le.trans (le_max_right _ _)))

theorem ramp_lipschitz (hA : 0 ≤ A) (a t x y : ℝ) :
    |ramp a A t x - ramp a A t y| ≤ A * |x-y| := by
  have h : 0 ≤ A * |x-y| := mul_nonneg hA (abs_nonneg _)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa) ?_)
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hA]

/-- The witnessed separation covers a complete bin and at least one
more bin width at each end. -/
theorem inner_bin (hD : 0 < D) (hx : 0 ≤ x) (hy : y ≤ (m : ℝ) * D)
    (hg : 4 * D ≤ y-x) :
    ∃ i : Fin m, x + D ≤ (i.val : ℝ) * D ∧ ((i.val : ℝ) + 1) * D + D ≤ y := by
  let j := ⌊x / D⌋₊
  have hl : (j : ℝ) * D ≤ x := (le_div_iff₀ hD).mp (Nat.floor_le (by positivity))
  have hu : x < ((j : ℝ) + 1) * D := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one _)
  have hlt : j + 2 < m := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply lt_of_mul_lt_mul_right _ hD.le
    push_cast
    linarith
  refine ⟨⟨j+2, hlt⟩, ?_, ?_⟩ <;> push_cast <;> linarith

variable [Fintype α]

/-- Count positions on the open transition only. Positions at the two
ends already have exact plateau values. -/
def transition (v : α → ℝ) (t w : ℝ) := univ.filter fun i => t < v i ∧ v i < t + w

theorem sparse_slot (v : α → ℝ) (t : ℝ) (hw : 0 < w)
    (hr : 0 < r) (hr' : (r : ℝ) * w ≤ D) :
    ∃ u : ℝ, t ≤ u ∧ u + w ≤ t + D ∧
      r * (transition v u w).card ≤ Fintype.card α := by
  classical
  let s (i : Fin r) := t + (i.val : ℝ) * w
  let E (i : Fin r) := transition v (s i) w
  have hpair (i j : Fin r) (h : i.val < j.val) : Disjoint (E i) (E j) := by
    have hh : s i + w ≤ s j := by
      have h₀ : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h
      unfold s
      linarith only [mul_le_mul_of_nonneg_right h₀ hw.le]
    apply disjoint_left.mpr
    intro k hi hj
    exact ((mem_filter.mp hj).2.1.trans (mem_filter.mp hi).2.2).not_ge hh
  have hd : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint E := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with hl | hl
    · exact hpair i j hl
    · exact (hpair j i hl).symm
  have hn : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_min_image _ (fun i => (E i).card) hn
  refine ⟨s i, le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · have hi' : (i.val : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast i.isLt
    unfold s
    linarith only [mul_le_mul_of_nonneg_right hi' hw.le, hr']
  · have h : ∑ _j : Fin r, (E i).card ≤ ∑ j : Fin r, (E j).card := sum_le_sum hi
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_biUnion hd] at h
    exact h.trans (card_le_univ _)

theorem low_transition (v : α → ℝ) (t : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hA : 2 * (m : ℝ) ≤ A) :
    ∃ u : ℝ, t ≤ u ∧ u + a / A ≤ t + a / m ∧
      A * ((transition v u (a / A)).card : ℝ) ≤ 2 * m * (Fintype.card α : ℝ) := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hA' : 0 < A := by linarith
  let n := ⌊A / m⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((le_div_iff₀ hm').mpr (by linarith))
  have hn' : (n : ℝ) * m ≤ A := (le_div_iff₀ hm').mp (Nat.floor_le (by positivity))
  have hc : A < ((n : ℝ) + 1) * m := (div_lt_iff₀ hm').mp (Nat.lt_floor_add_one _)
  have hh : (n : ℝ) * (a / A) ≤ a / m := by
    rw [← mul_div_assoc, div_le_div_iff₀ hA' hm']
    linarith only [mul_le_mul_of_nonneg_left hn' ha.le]
  obtain ⟨u, hu, hu', hcount⟩ := sparse_slot v t (by positivity) hn hh
  refine ⟨u, hu, hu', ?_⟩
  have hcount' : (n : ℝ) * ((transition v u (a / A)).card : ℝ) ≤ Fintype.card α := by
    exact_mod_cast hcount
  have hnn : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsize : A ≤ 2 * m * (n : ℝ) := by
    linarith only [hc, mul_le_mul_of_nonneg_right hnn hm'.le]
  apply le_trans (mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcount' (by positivity)

/-- All thresholds for a clipped map. The bin width is half the
shortest gap divided by four. -/
theorem thresholds (v : α → ℝ) (ha : 0 < a) (hm : 0 < m)
    (hA : 2 * (m : ℝ) ≤ A) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 2 * a) :
    ∃ u : Fin (2*m) → ℝ,
      (∀ j, A * ((transition v (u j) (a/A)).card : ℝ) ≤
        2 * m * (Fintype.card α : ℝ)) ∧
      ∀ i k, 4 * (a / m) ≤ v k - v i →
        ∃ j, v i + a / m ≤ u j ∧ u j + a / A + a / m ≤ v k := by
  choose u hu hu' hcount using fun j : Fin (2*m) =>
    low_transition v ((j.val : ℝ) * (a / m)) ha hm hA
  refine ⟨u, hcount, fun i k hk => ?_⟩
  have hm' : 0 < (m : ℝ) := by positivity
  have he : (↑(2*m) : ℝ) * (a / m) = 2*a := by push_cast; field_simp
  obtain ⟨j, hj, hj'⟩ := inner_bin (m := 2*m) (by positivity) (hv i).1 ((hv k).2.trans_eq he.symm) hk
  exact ⟨j, hj.trans (hu j), by linarith only [hu' j, hj']⟩

end
end SFM.BaseField
