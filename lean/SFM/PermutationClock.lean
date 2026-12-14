module
public import SFM.Core
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform permutation of tiles

All indices are zero based. For an order `π`, `π j` is the tile at slot `j`.
The coefficient row at `j` has diagonal entry one and vanishing sums on
each strict side. Its adjacent differences have a harmonic bound.

Uniform permutation identities are written as sums over the entire
permutation group. This keeps them exact even for a single tile or no tiles.
They apply at fixed input before any conditioning on a cell observation.
-/

@[expose] public section

noncomputable section

namespace SFM.PermutationClock

open Finset

variable {n : ℕ}

/-! ## The coefficient rows -/

/-- Left half of a row on the zero-based ranks `0 ≤ h ≤ j`. -/
def ramp (j h : ℕ) : ℝ := 2 * ((h : ℝ) + 1) / ((j : ℝ) + 1) - 1

/-- The right half is the reflection of the left half. -/
def coeff (j h : Fin n) : ℝ :=
  if h ≤ j then ramp j.val h.val else ramp j.rev.val h.rev.val

@[simp] theorem ramp_self (j : ℕ) : ramp j j = 1 := by
  have hn : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [ramp, mul_div_cancel_right₀ _ hn]
  norm_num

@[simp] theorem coeff_self (j : Fin n) : coeff j j = 1 := by simp [coeff]

theorem coeff_rev (j h : Fin n) : coeff j.rev h.rev = coeff j h := by
  rcases lt_trichotomy h j with hl | rfl | hr
  · simp only [coeff, Fin.rev_le_rev, Fin.rev_rev, not_le.mpr hl, hl.le, ↓reduceIte]
  · rw [coeff_self, coeff_self]
  · simp only [coeff, Fin.rev_le_rev, hr.le, not_le.mpr hr, ↓reduceIte]

theorem ramp_bound {j h : ℕ} (hh : h ≤ j) : |ramp j h| ≤ 1 := by
  have h0 : 0 < (j : ℝ) + 1 := by positivity
  have hm : (h : ℝ) ≤ (j : ℝ) := by exact_mod_cast hh
  unfold ramp
  rw [abs_le]
  constructor
  · linarith only [show 0 ≤ 2 * ((h : ℝ) + 1) / ((j : ℝ) + 1) by positivity]
  · rw [sub_le_iff_le_add, div_le_iff₀ h0]
    linarith only [hm]

theorem coeff_bound (j h : Fin n) : |coeff j h| ≤ 1 := by
  unfold coeff
  split
  · rename_i hh
    exact ramp_bound hh
  · rename_i hh
    exact ramp_bound (Fin.rev_le_rev.mpr (le_of_not_ge hh))

/-- Reflection within the strict left prefix sends each coefficient to
its additive inverse. -/
theorem left_sum (j : Fin n) : ∑ h : Fin n with h < j, coeff j h = 0 := by
  let S := univ.filter (fun h : Fin n ↦ h < j)
  have hlt (h : Fin n) (hh : h ∈ S) : h.val < j.val := (mem_filter.mp hh).2
  let flip (h : Fin n) (_ : h ∈ S) : Fin n :=
    ⟨j.val - (h.val + 1), by omega⟩
  have hin (h : Fin n) (hh : h ∈ S) : flip h hh ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have := hlt h hh
    simp only [flip, Fin.lt_def]
    omega
  have hback (h : Fin n) (hh : h ∈ S) : flip (flip h hh) (hin h hh) = h := by
    have := hlt h hh
    apply Fin.ext
    simp only [flip]
    omega
  have he : ∑ h ∈ S, coeff j h = ∑ h ∈ S, -coeff j h := by
    refine sum_bij' flip flip hin hin hback hback ?_
    intro h hh
    have ha : h < j := (mem_filter.mp hh).2
    have hb : flip h hh < j := (mem_filter.mp (hin h hh)).2
    rw [coeff, coeff, ite_eq_left ha.le, ite_eq_left hb.le, ramp, ramp]
    simp only [flip, Nat.cast_sub (hlt h hh), Nat.cast_succ]
    have hp : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [sum_neg_distrib] at he
  change ∑ h ∈ S, coeff j h = 0
  linarith only [he]

theorem right_sum (j : Fin n) : ∑ h : Fin n with j < h, coeff j h = 0 := by
  rw [← left_sum j.rev]
  refine sum_equiv Fin.revPerm (fun i ↦ ?_) (fun i _ ↦ ?_)
  · simp [Fin.rev_lt_rev]
  · exact (coeff_rev j i).symm

private theorem strict_sides (j : Fin n) (g : Fin n → ℝ) :
    ∑ h, g h = (∑ h with h < j, g h) + (∑ h with j < h, g h) + g j := by
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_filter_add_sum_filter_not _ (· < j)]
  have hl : ((univ.erase j).filter (· < j)) = univ.filter (· < j) := by
    ext h
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨And.right, fun h ↦ ⟨h.ne, h⟩⟩
  have hr : ((univ.erase j).filter (fun h ↦ ¬h < j)) = univ.filter (j < ·) := by
    ext h
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, not_lt]
    exact ⟨fun h ↦ lt_of_le_of_ne h.2 (Ne.symm h.1), fun h ↦ ⟨h.ne', h.le⟩⟩
  rw [hl, hr]

theorem coeff_sum (j : Fin n) : ∑ h, coeff j h = 1 := by
  rw [strict_sides j, left_sum, right_sum, coeff_self, add_zero, zero_add]

/-! ## Bounds on successive rows -/

theorem ramp_adjacent {j h : ℕ} (hh : h ≤ j) :
    |ramp (j + 1) h - ramp j h| ≤ 2 / ((j : ℝ) + 2) := by
  have he : ramp (j + 1) h - ramp j h =
      -(2 * ((h : ℝ) + 1) / (((j : ℝ) + 1) * (j + 2))) := by
    simp only [ramp, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [he, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hm : (h : ℝ) ≤ (j : ℝ) := by exact_mod_cast hh
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (j : ℝ) + 2 by positivity)]

/-- A bound for the change between zero-based rows `j` and `j+1`. -/
def gap (j : Fin n) : ℝ := max (2 / ((j.val : ℝ) + 2)) (2 / ((j.rev.val : ℝ) + 2))

theorem gap_pos (j : Fin n) : 0 < gap j :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

private theorem adjacent_left (j : Fin n) {h : Fin (n + 1)} (hh : h ≤ j.castSucc) :
    |coeff j.succ h - coeff j.castSucc h| ≤ 2 / ((j.val : ℝ) + 2) := by
  rw [coeff, coeff, ite_eq_left (hh.trans Fin.castSucc_lt_succ.le), ite_eq_left hh,
    Fin.val_succ, Fin.val_castSucc]
  exact ramp_adjacent hh

theorem adjacent_bound (j : Fin n) (h : Fin (n + 1)) :
    |coeff j.succ h - coeff j.castSucc h| ≤ gap j := by
  by_cases hh : h ≤ j.castSucc
  · exact (adjacent_left j hh).trans (le_max_left _ _)
  have hr : j.succ ≤ h := lt_of_not_ge hh
  have hs : h.rev ≤ j.rev.castSucc := by rw [← Fin.rev_succ]; exact Fin.rev_le_rev.mpr hr
  rw [← coeff_rev j.succ h, ← coeff_rev j.castSucc h, Fin.rev_succ, Fin.rev_castSucc, abs_sub_comm]
  exact (adjacent_left j.rev hs).trans (le_max_right _ _)

theorem adjacent_sum (j : Fin n) : ∑ h, (coeff j.succ h - coeff j.castSucc h) = 0 := by
  rw [sum_sub_distrib, coeff_sum, coeff_sum, sub_self]

private theorem dyadic_harmonic (k : ℕ) :
    (∑ i ∈ range (2 ^ k), 1 / ((i : ℝ) + 1)) ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let p := 2 ^ k
    have hp : 0 < (p : ℝ) := by unfold p; positivity
    have ht : (∑ i ∈ range p, 1 / (((p + i : ℕ) : ℝ) + 1)) ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ range p, 1 / (p : ℝ) := by
          refine sum_le_sum ?_
          intro i _
          apply one_div_le_one_div_of_le hp
          rw [Nat.cast_add]
          linarith only [Nat.cast_nonneg (α := ℝ) i]
        _ = 1 := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
    rw [Nat.pow_succ, Nat.mul_two, sum_range_add, Nat.cast_succ]
    exact add_le_add ih ht

theorem harmonic_bound (n : ℕ) :
    (∑ i : Fin n, 1 / ((i.val : ℝ) + 1)) ≤ (Nat.clog 2 n : ℝ) + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / ((i : ℝ) + 1))]
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_pow_clog (b := 2) (by decide) n)) (fun _ _ _ ↦ by positivity))
    (dyadic_harmonic _)

/-- Total variation of the rows is logarithmic in the group size. -/
theorem gap_sum (n : ℕ) : (∑ j : Fin n, gap j) ≤ 4 * ((Nat.clog 2 n : ℝ) + 1) := by
  have h (j : Fin n) : 2 / ((j.val : ℝ) + 2) ≤ 2 * (1 / ((j.val : ℝ) + 1)) := by
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    _ ≤ ∑ j : Fin n, (2 * (1 / ((j.val : ℝ) + 1)) + 2 * (1 / ((j.rev.val : ℝ) + 1))) := by
      refine sum_le_sum ?_
      intro j _
      exact max_le ((h j).trans (le_add_of_nonneg_right (by positivity)))
        ((h j.rev).trans (le_add_of_nonneg_left (by positivity)))
    _ = 4 * ∑ j : Fin n, 1 / ((j.val : ℝ) + 1) := by
      have hr := Equiv.sum_comp (Fin.revPerm (n := n)) (fun j ↦ 1 / ((j.val : ℝ) + 1))
      simp only [Fin.revPerm_apply] at hr
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_bound n) (by norm_num)

/-! ## The permutation identity -/

abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

/-- The labels in the slots strictly earlier than `j`, forgetting their order. -/
def previous (π : Order n) (j : Fin n) : Finset (Fin n) :=
  (univ.filter (· < j)).image π

/-- A linear statistic of a permutation. -/
def statistic (c U : Fin n → ℝ) (π : Order n) : ℝ := ∑ h, c h * U (π h)

def rowScore (U : Fin n → ℝ) (π : Order n) (j : Fin n) : ℝ := statistic (coeff j) U π

/-- Swap two slots, preserving the uniform law on orders. -/
def swapSlots (a b : Fin n) : Equiv.Perm (Order n) where
  toFun π := (Equiv.swap a b).trans π
  invFun π := (Equiv.swap a b).trans π
  left_inv π := Equiv.ext fun i ↦ by simp
  right_inv π := Equiv.ext fun i ↦ by simp

theorem swapSlots_apply (a b : Fin n) (π : Order n) (h : Fin n) :
    swapSlots a b π h = π (Equiv.swap a b h) := rfl

def SameSide (j a b : Fin n) : Prop := a < j ∧ b < j ∨ j < a ∧ j < b

theorem swap_current (π : Order n) {j a b : Fin n} (h : SameSide j a b) :
    swapSlots a b π j = π j := by
  rw [swapSlots_apply]
  rcases h with h | h
  · rw [Equiv.swap_apply_of_ne_of_ne h.1.ne' h.2.ne']
  · rw [Equiv.swap_apply_of_ne_of_ne h.1.ne h.2.ne]

theorem swap_previous (π : Order n) {j a b : Fin n} (h : SameSide j a b) :
    previous (swapSlots a b π) j = previous π j := by
  have hs (k : Fin n) (hk : k < j) : Equiv.swap a b k < j := by
    rcases h with h | h
    · rw [Equiv.swap_apply_def]
      split
      · exact h.2
      split
      · exact h.1
      · exact hk
    · rw [Equiv.swap_apply_of_ne_of_ne (hk.trans h.1).ne (hk.trans h.2).ne]
      exact hk
  ext x
  simp only [previous, mem_image, mem_filter, mem_univ, true_and, swapSlots_apply]
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨Equiv.swap a b k, hs k hk, he⟩
  · rintro ⟨k, hk, he⟩
    exact ⟨Equiv.swap a b k, hs k hk, by rw [Equiv.swap_apply_self, he]⟩

/-- If the multiplier is unchanged by exchanging two slots, its product
with a test has the same expectation at either slot. -/
theorem slot_exchange {a b : Fin n}
    (F : Order n → ℝ) (hF : ∀ π, F (swapSlots a b π) = F π) (U : Fin n → ℝ) :
    ∑ π : Order n, F π * U (π a) = ∑ π : Order n, F π * U (π b) := by
  rw [← Equiv.sum_comp (swapSlots a b) (fun π ↦ F π * U (π a))]
  exact sum_congr rfl fun π _ ↦ by rw [hF, swapSlots_apply, Equiv.swap_apply_left]

private theorem zero_on_side (S : Finset (Fin n)) (c g : Fin n → ℝ)
    (hc : ∑ i ∈ S, c i = 0) (hg : ∀ i ∈ S, ∀ j ∈ S, g i = g j) :
    ∑ i ∈ S, c i * g i = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  calc
    _ = ∑ i ∈ S, c i * g j := sum_congr rfl fun i hi ↦ by rw [hg i hi j hj]
    _ = 0 := by rw [← sum_mul, hc, zero_mul]

theorem reproduce (j : Fin n) (g : Fin n → ℝ)
    (hg : ∀ a b, SameSide j a b → g a = g b) :
    ∑ h, coeff j h * g h = g j := by
  have hl := zero_on_side _ _ g (left_sum j)
    (fun a ha b hb ↦ hg a b (.inl ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩))
  have hr := zero_on_side _ _ g (right_sum j)
    (fun a ha b hb ↦ hg a b (.inr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩))
  rw [strict_sides j, hl, hr, coeff_self, one_mul, zero_add, zero_add]

/-- Discrete clock identity for any quantity unchanged by transpositions on
a strict side of the inspected slot. -/
theorem permutation_identity (j : Fin n) (F : Order n → ℝ)
    (hF : ∀ a b, SameSide j a b → ∀ π, F (swapSlots a b π) = F π) (U : Fin n → ℝ) :
    ∑ π : Order n, F π * U (π j) = ∑ π : Order n, F π * rowScore U π j := by
  let g (h : Fin n) := ∑ π : Order n, F π * U (π h)
  have hg : ∀ a b, SameSide j a b → g a = g b :=
    fun a b h ↦ slot_exchange F (hF a b h) U
  calc
    _ = ∑ h, coeff j h * g h := (reproduce j g hg).symm
    _ = _ := by
      simp only [g, rowScore, statistic, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- In particular the hypothesis holds when the multiplier uses just the
set of earlier labels and the current label, as in a tile jump. -/
theorem prefix_identity (j : Fin n) (F : Finset (Fin n) → Fin n → ℝ) (U : Fin n → ℝ) :
    ∑ π : Order n, F (previous π j) (π j) * U (π j) =
      ∑ π : Order n, F (previous π j) (π j) * rowScore U π j := by
  refine permutation_identity j (fun π ↦ F (previous π j) (π j)) ?_ U
  intro a b h π
  rw [swap_previous π h, swap_current π h]

/-! ## Summation by parts -/

/-- Inserting the opposite block just after the tile instead of just before
decreases the local slack by this signed quantity. -/
def decrease (D : Fin (n + 1) → ℝ) (j : Fin n) : ℝ := D j.castSucc - D j.succ

theorem summation_by_parts (D : Fin (n + 2) → ℝ) (r : Fin (n + 1) → ℝ) :
    ∑ j, decrease D j * r j =
      D 0 * r 0 - D (Fin.last (n + 1)) * r (Fin.last n) +
        ∑ j : Fin n, D j.succ.castSucc * (r j.succ - r j.castSucc) := by
  simp only [decrease, sub_mul, mul_sub, sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun j : Fin (n + 1) ↦ D j.castSucc * r j),
    Fin.sum_univ_castSucc (fun j : Fin (n + 1) ↦ D j.succ * r j)]
  simp only [Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
  ring

/-- The slacks themselves may depend on the full order. Only their first
differences are required to depend on a prefix set and its next tile. -/
def PrefixDecreases (D : Order n → Fin (n + 1) → ℝ) : Prop :=
  ∃ F : Fin n → Finset (Fin n) → Fin n → ℝ,
    ∀ π j, decrease (D π) j = F j (previous π j) (π j)

theorem average_decreases (D : Order n → Fin (n + 1) → ℝ)
    (hD : PrefixDecreases D) (U : Fin n → ℝ) :
    ∑ π : Order n, ∑ j, decrease (D π) j * U (π j) =
      ∑ π : Order n, ∑ j, decrease (D π) j * rowScore U π j := by
  obtain ⟨F, hF⟩ := hD
  rw [sum_comm, sum_comm (s := univ (α := Order n))]
  refine sum_congr rfl ?_
  intro j _
  simp only [hF]
  exact prefix_identity j (F j) U

theorem average_by_parts (D : Order (n + 1) → Fin (n + 2) → ℝ)
    (hD : PrefixDecreases D) (U : Fin (n + 1) → ℝ) :
    ∑ π : Order (n + 1), ∑ j, decrease (D π) j * U (π j) =
      ∑ π : Order (n + 1), (D π 0 * rowScore U π 0 -
        D π (Fin.last (n + 1)) * rowScore U π (Fin.last n) +
        ∑ j : Fin n, D π j.succ.castSucc * (rowScore U π j.succ - rowScore U π j.castSucc)) := by
  rw [average_decreases D hD U]
  exact sum_congr rfl fun π _ ↦ summation_by_parts (D π) (rowScore U π)

/-- The score conditions on a regular permutation. -/
def Regular (U : Fin (n + 1) → ℝ) (π : Order (n + 1)) (B : ℝ) : Prop :=
  |rowScore U π 0| ≤ B ∧ |rowScore U π (Fin.last n)| ≤ B ∧
    ∀ j : Fin n, |rowScore U π j.succ - rowScore U π j.castSucc| ≤ B * gap j

/-- This deterministic positive combination of slacks has total coefficient
at most two plus the harmonic variation of the kernel. -/
def slackCost (D : Fin (n + 2) → ℝ) : ℝ :=
  D 0 + D (Fin.last (n + 1)) + ∑ j : Fin n, D j.succ.castSucc * gap j

theorem slackCost_nonneg {D : Fin (n + 2) → ℝ} (hD : ∀ j, 0 ≤ D j) :
    0 ≤ slackCost D :=
  add_nonneg (add_nonneg (hD _) (hD _))
    (sum_nonneg fun j _ ↦ mul_nonneg (hD _) (gap_pos j).le)

theorem regular_bound {D : Fin (n + 2) → ℝ} (hD : ∀ j, 0 ≤ D j)
    {U : Fin (n + 1) → ℝ} {π : Order (n + 1)} {B : ℝ} (h : Regular U π B) :
    |∑ j, decrease D j * rowScore U π j| ≤ B * slackCost D := by
  rw [summation_by_parts, slackCost, mul_add, mul_add, mul_sum]
  refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_sub _ _) ?_) ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (hD _), abs_of_nonneg (hD _),
      mul_comm B, mul_comm B]
    exact add_le_add (mul_le_mul_of_nonneg_left h.1 (hD _))
      (mul_le_mul_of_nonneg_left h.2.1 (hD _))
  · refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
    intro j _
    rw [abs_mul, abs_of_nonneg (hD _), mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (h.2.2 j) (hD _)

theorem rowScore_bound {U : Fin n → ℝ} (hu : ∀ a, |U a| ≤ 1) (π : Order n) (j : Fin n) :
    |rowScore U π j| ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ h, |coeff j h * U (π h)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h : Fin n, (1 : ℝ) := by
      refine sum_le_sum ?_
      intro h _
      rw [abs_mul]
      exact (mul_le_mul (coeff_bound j h) (hu _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

/-- The exceptional event can be charged to actual total variation, without
summing endpoint slacks a second time. -/
theorem exceptional_bound {D : Fin (n + 1) → ℝ} {U : Fin n → ℝ} (hu : ∀ a, |U a| ≤ 1)
    (π : Order n) :
    |∑ j, decrease D j * rowScore U π j| ≤ (n : ℝ) * ∑ j, |decrease D j| := by
  rw [mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro j _
  rw [abs_mul, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (rowScore_bound hu π j) (abs_nonneg _)

end SFM.PermutationClock

end
