module
public import SFM.PermutationClock
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Even moments of a linear statistic of a uniform permutation

Take a permutation and swap two independently chosen slots, allowing the
same slot twice. This is an exchangeable pair. The average change of the
centered statistic is proportional to the statistic, and its mean squared
change is bounded using just the row bound and the squared norm of the input.

All estimates below are finite sums and counts. No independence between
the permutation statistic and a slack tested against it is used.
-/

@[expose] public section

noncomputable section

namespace SFM.PermutationClock

open Finset

variable {n : ℕ}

/-- Center by the product of the coefficient sum and the mean input value. -/
def centered (c U : Fin n → ℝ) (π : Order n) : ℝ :=
  statistic c U π - (∑ i, c i) * (∑ i, U i) / (n : ℝ)

/-- A transposition changes just two terms. -/
theorem swap_change (c U : Fin n → ℝ) (π : Order n) (a b : Fin n) :
    centered c U π - centered c U (swapSlots a b π) =
      (c a - c b) * (U (π a) - U (π b)) := by
  rw [centered, centered, sub_sub_sub_cancel_right, statistic, statistic, ← sum_sub_distrib]
  calc
    _ = ∑ h, ((if h = a then c a * (U (π a) - U (π b)) else 0) +
               (if h = b then c b * (U (π b) - U (π a)) else 0)) := by
      refine sum_congr rfl ?_
      intro h _
      rw [swapSlots_apply]
      by_cases ha : h = a
      · subst h
        by_cases hb : a = b
        · subst b
          simp
        simp [hb, mul_sub]
      · by_cases hb : h = b
        · subst h
          simp [ha, mul_sub]
        simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
    _ = _ := by
      rw [sum_add_distrib]
      simp
      ring

private theorem pair_sum (x y : Fin n → ℝ) :
    ∑ a, ∑ b, (x a - x b) * (y a - y b) =
      2 * n * ∑ i, x i * y i - 2 * (∑ i, x i) * (∑ i, y i) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

/-- Exact drift, with both uniform slot normalizations cleared. -/
theorem swap_drift (c U : Fin n → ℝ) (π : Order n) :
    ∑ a, ∑ b, (centered c U π - centered c U (swapSlots a b π)) =
      2 * n * centered c U π := by
  by_cases hn : n = 0
  · subst n
    simp
  simp_rw [swap_change]
  rw [pair_sum c (fun i ↦ U (π i)), Equiv.sum_comp π U, centered, statistic]
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- Second moment of a transposition at each fixed permutation. -/
theorem swap_square {c U : Fin n → ℝ} {b K : ℝ}
    (hc : ∀ h, |c h| ≤ b) (hU : ∑ i, U i ^ 2 ≤ K ^ 2) (π : Order n) :
    ∑ a, ∑ j, (centered c U π - centered c U (swapSlots a j π)) ^ 2 ≤
      8 * n * b ^ 2 * K ^ 2 := by
  calc
    _ ≤ ∑ a, ∑ j, (2 * b) ^ 2 * ((U (π a) - U (π j)) * (U (π a) - U (π j))) := by
      refine sum_le_sum fun a _ ↦ sum_le_sum fun j _ ↦ ?_
      have hdiff := (abs_sub (c a) (c j)).trans (add_le_add (hc a) (hc j))
      rw [← two_mul] at hdiff
      rw [swap_change, mul_pow, ← sq]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hdiff.trans (le_abs_self _))) (sq_nonneg _)
    _ ≤ _ := by
      simp only [← mul_sum]
      rw [pair_sum (fun i ↦ U (π i)) (fun i ↦ U (π i))]
      have hm : ∑ i, U (π i) * U (π i) ≤ K ^ 2 := by
        simp only [← sq]
        exact (Equiv.sum_comp π (fun i ↦ U i ^ 2)).le.trans hU
      have ht : 2 * (n : ℝ) * (∑ i, U (π i) * U (π i)) -
          2 * (∑ i, U (π i)) * (∑ i, U (π i)) ≤ 2 * n * K ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * (n : ℝ) by positivity),
          sq_nonneg (∑ i, U (π i))]
      exact (mul_le_mul_of_nonneg_left ht (sq_nonneg (2 * b))).trans_eq (by ring)

/-! ## A power estimate and exchangeability -/

private theorem monomial_le (x y : ℝ) (p : ℕ) {i : ℕ} (hi : i ≤ 2 * p) :
    x ^ i * y ^ (2 * p - i) ≤ x ^ (2 * p) + y ^ (2 * p) := by
  let M := max |x| |y|
  calc
    _ ≤ |x ^ i * y ^ (2 * p - i)| := le_abs_self _
    _ ≤ M ^ i * M ^ (2 * p - i) := by
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
        (by positivity) (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
    _ = M ^ (2 * p) := by rw [← pow_add, Nat.add_sub_of_le hi]
    _ ≤ _ := by
      unfold M
      rcases le_total |x| |y| with h | h
      · rw [max_eq_right h, (even_two_mul p).pow_abs]
        exact le_add_of_nonneg_left ((even_two_mul p).pow_nonneg _)
      · rw [max_eq_left h, (even_two_mul p).pow_abs]
        exact le_add_of_nonneg_right ((even_two_mul p).pow_nonneg _)

/-- Symmetrizing the power increment converts one signed difference into
a squared difference. -/
theorem paired_power (x y : ℝ) (p : ℕ) :
    (x - y) * x ^ (2 * p + 1) + (y - x) * y ^ (2 * p + 1) ≤
      (2 * (p : ℝ) + 1) *
        ((x - y) ^ 2 * x ^ (2 * p) + (y - x) ^ 2 * y ^ (2 * p)) := by
  let N := 2 * p + 1
  have hsum : (∑ i ∈ range N, x ^ i * y ^ (N - 1 - i)) ≤
      (2 * (p : ℝ) + 1) * (x ^ (2 * p) + y ^ (2 * p)) := by
    have hs := sum_le_card_nsmul (range N) (fun i ↦ x ^ i * y ^ (N - 1 - i))
      (x ^ (2 * p) + y ^ (2 * p)) (fun i hi ↦ monomial_le x y p (Nat.le_of_lt_succ (mem_range.mp hi)))
    simpa only [N, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat] using hs
  calc
    _ = (x ^ N - y ^ N) * (x - y) := by unfold N; ring
    _ = (∑ i ∈ range N, x ^ i * y ^ (N - 1 - i)) * (x - y) ^ 2 := by
      rw [← geom_sum₂_mul, sq, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsum (sq_nonneg _)).trans_eq (by ring)

/-- Ordered transpositions, summed over the entire group. -/
def pairTotal (S : Order n → ℝ) (H : ℝ → ℝ → ℝ) : ℝ :=
  ∑ π : Order n, ∑ a, ∑ b, H (S π) (S (swapSlots a b π))

theorem swapSlots_twice (a b : Fin n) (π : Order n) :
    swapSlots a b (swapSlots a b π) = π := by
  apply Equiv.ext
  intro i
  rw [swapSlots_apply, swapSlots_apply, Equiv.swap_apply_self]

theorem exchangeable (S : Order n → ℝ) (H : ℝ → ℝ → ℝ) :
    pairTotal S (fun x y ↦ H y x) = pairTotal S H := by
  unfold pairTotal
  rw [sum_comm, sum_comm (s := univ (α := Order n))]
  refine sum_congr rfl ?_
  intro a _
  rw [sum_comm, sum_comm (s := univ (α := Order n))]
  refine sum_congr rfl ?_
  intro b _
  have hs := Equiv.sum_comp (swapSlots a b) (fun π ↦ H (S π) (S (swapSlots a b π)))
  simpa only [swapSlots_twice] using hs

theorem paired_total (S : Order n → ℝ) (H : ℝ → ℝ → ℝ) :
    pairTotal S (fun x y ↦ H x y + H y x) = 2 * pairTotal S H := by
  have h := exchangeable S H
  simp only [pairTotal, sum_add_distrib] at h ⊢
  rw [h, two_mul]

theorem pair_power_bound (S : Order n → ℝ) (p : ℕ) :
    pairTotal S (fun x y ↦ (x - y) * x ^ (2 * p + 1)) ≤
      (2 * (p : ℝ) + 1) * pairTotal S (fun x y ↦ (x - y) ^ 2 * x ^ (2 * p)) := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [← paired_total, mul_left_comm (2 : ℝ), ← paired_total]
  simp only [pairTotal, mul_sum]
  exact sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ paired_power _ _ p

/-! ## Recurrence for the even moments -/

/-- The unnormalized moment of order `2p`. -/
def moment (c U : Fin n → ℝ) (p : ℕ) : ℝ :=
  ∑ π : Order n, centered c U π ^ (2 * p)

theorem moment_nonneg (c U : Fin n → ℝ) (p : ℕ) : 0 ≤ moment c U p :=
  sum_nonneg fun _ _ ↦ (even_two_mul p).pow_nonneg _

theorem drift_moment (c U : Fin n → ℝ) (p : ℕ) :
    pairTotal (centered c U) (fun x y ↦ (x - y) * x ^ (2 * p + 1)) =
      2 * n * moment c U (p + 1) := by
  rw [pairTotal, moment, mul_sum]
  refine sum_congr rfl ?_
  intro π _
  simp only [← sum_mul, swap_drift]
  ring

theorem square_moment {c U : Fin n → ℝ} {b K : ℝ}
    (hc : ∀ h, |c h| ≤ b) (hU : ∑ i, U i ^ 2 ≤ K ^ 2) (p : ℕ) :
    pairTotal (centered c U) (fun x y ↦ (x - y) ^ 2 * x ^ (2 * p)) ≤
      8 * n * b ^ 2 * K ^ 2 * moment c U p := by
  rw [pairTotal, moment, mul_sum]
  refine sum_le_sum ?_
  intro π _
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (swap_square hc hU π) ((even_two_mul p).pow_nonneg _)

/-- The even-moment argument does not require independence between the
successive values of a permutation. -/
theorem moment_step (hn : 0 < n) {c U : Fin n → ℝ} {b K : ℝ}
    (hc : ∀ h, |c h| ≤ b) (hU : ∑ i, U i ^ 2 ≤ K ^ 2) (p : ℕ) :
    moment c U (p + 1) ≤ 4 * (2 * p + 1 : ℝ) * b ^ 2 * K ^ 2 * moment c U p := by
  have h := pair_power_bound (centered c U) p
  rw [drift_moment] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (n : ℝ) by positivity)
  refine le_trans h ?_
  exact (mul_le_mul_of_nonneg_left (square_moment hc hU p) (by positivity)).trans_eq (by ring)

theorem moment_bound (hn : 0 < n) {c U : Fin n → ℝ} {b K : ℝ}
    (hc : ∀ h, |c h| ≤ b) (hU : ∑ i, U i ^ 2 ≤ K ^ 2) {p L : ℕ} (hp : p ≤ L) :
    moment c U p ≤ (8 * (L : ℝ) * b ^ 2 * K ^ 2) ^ p * Fintype.card (Order n) := by
  induction p with
  | zero => simp [moment]
  | succ p ih =>
    rw [pow_succ', mul_assoc]
    have hL : (p : ℝ) + 1 ≤ L := by exact_mod_cast hp
    have hfac : 4 * (2 * p + 1 : ℝ) * b ^ 2 * K ^ 2 ≤ 8 * (L : ℝ) * b ^ 2 * K ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg _)) (sq_nonneg _)
    exact (moment_step hn hc hU p).trans
      (mul_le_mul hfac (ih (Nat.le_of_succ_le hp)) (moment_nonneg _ _ _) (by positivity))

/-- All orders whose centered score exceeds the given two-sided threshold. -/
def tail (c U : Fin n → ℝ) (x : ℝ) : Finset (Order n) :=
  univ.filter fun π ↦ x < |centered c U π|

theorem markov_count (c U : Fin n → ℝ) {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    ((tail c U x).card : ℝ) * x ^ (2 * p) ≤ moment c U p := by
  calc
    _ = ∑ _π ∈ tail c U x, x ^ (2 * p) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ π ∈ tail c U x, centered c U π ^ (2 * p) := by
      refine sum_le_sum ?_
      intro π hπ
      rw [← (even_two_mul p).pow_abs (centered c U π)]
      exact pow_le_pow_left₀ hx (mem_filter.mp hπ).2.le _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ ↦ (even_two_mul p).pow_nonneg _)

/-- A polynomially rare event is obtained with a logarithmic moment order.
The displayed threshold is linear in that order to keep the formula rational. -/
theorem tail_count (hn : 0 < n) {c U : Fin n → ℝ} {b K : ℝ}
    (hb : 0 < b) (hK : 0 < K) (hc : ∀ h, |c h| ≤ b) (hU : ∑ i, U i ^ 2 ≤ K ^ 2)
    {p : ℕ} (hp : 0 < p) :
    2 ^ p * (tail c U (4 * (p : ℝ) * b * K)).card ≤ Fintype.card (Order n) := by
  let x := 4 * (p : ℝ) * b * K
  let A := 8 * (p : ℝ) * b ^ 2 * K ^ 2
  have ha : 0 < A := by unfold A; positivity
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hbase : 2 * A ≤ x ^ 2 := by
    unfold A x
    have hh := mul_le_mul_of_nonneg_left hp' (show 0 ≤ 16 * (p : ℝ) * b ^ 2 * K ^ 2 by positivity)
    linarith only [hh]
  have hpow : (2 : ℝ) ^ p * A ^ p ≤ x ^ (2 * p) := by
    rw [← mul_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hc' : (2 : ℝ) ^ p * (tail c U x).card ≤ (Fintype.card (Order n) : ℝ) := by
    apply le_of_mul_le_mul_left _ (pow_pos ha p)
    calc
      _ = ((tail c U x).card : ℝ) * (2 ^ p * A ^ p) := by ring
      _ ≤ ((tail c U x).card : ℝ) * x ^ (2 * p) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ moment c U p := markov_count c U (by unfold x; positivity) p
      _ ≤ _ := moment_bound hn hc hU le_rfl
  change 2 ^ p * (tail c U x).card ≤ Fintype.card (Order n)
  exact_mod_cast hc'

/-! ## Simultaneous regularity of the kernel rows -/

theorem mean_term_bound {U : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hU : ∑ i, U i ^ 2 ≤ K ^ 2) (j : Fin n) :
    |(∑ h, coeff j h) * (∑ i, U i) / (n : ℝ)| ≤ K := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  rw [coeff_sum, one_mul, abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm]
  calc
    _ ≤ ∑ i, |U i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, K := by
      refine sum_le_sum ?_
      intro i _
      have hi : U i ^ 2 ≤ ∑ a, U a ^ 2 := single_le_sum (f := fun a ↦ U a ^ 2)
        (fun a _ ↦ sq_nonneg _) (mem_univ i)
      exact abs_le_of_sq_le_sq (hi.trans hU) hK
    _ = _ := by simp

/-- The change of row has zero mean exactly. -/
def difference (j : Fin n) (h : Fin (n + 1)) : ℝ := coeff j.succ h - coeff j.castSucc h

theorem centered_difference (U : Fin (n + 1) → ℝ) (π : Order (n + 1)) (j : Fin n) :
    centered (difference j) U π = rowScore U π j.succ - rowScore U π j.castSucc := by
  have h : ∑ h, difference j h = 0 := adjacent_sum j
  rw [centered, h, zero_mul, zero_div, sub_zero]
  simp only [statistic, rowScore, difference, sub_mul, sum_sub_distrib]

/-- A single threshold for both ends and all adjacent differences. -/
def threshold (p : ℕ) (K : ℝ) : ℝ := (4 * (p : ℝ) + 1) * K

def irregular (U : Fin (n + 1) → ℝ) (B : ℝ) : Finset (Order (n + 1)) := by
  classical
  exact univ.filter fun π ↦ ¬Regular U π B

theorem mem_irregular {U : Fin (n + 1) → ℝ} {π : Order (n + 1)} {B : ℝ} :
    π ∈ irregular U B ↔ ¬Regular U π B := by
  classical
  simp [irregular]

theorem regular_of_small {U : Fin (n + 1) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hU : ∑ i, U i ^ 2 ≤ K ^ 2) (p : ℕ) (π : Order (n + 1))
    (h₀ : π ∉ tail (coeff 0) U (4 * (p : ℝ) * 1 * K))
    (hl : π ∉ tail (coeff (Fin.last n)) U (4 * (p : ℝ) * 1 * K))
    (hd : ∀ j : Fin n, π ∉ tail (difference j) U (4 * (p : ℝ) * gap j * K)) :
    Regular U π (threshold p K) := by
  have hend (j : Fin (n + 1)) (h : π ∉ tail (coeff j) U (4 * (p : ℝ) * 1 * K)) :
      |rowScore U π j| ≤ threshold p K := by
    have hs : |centered (coeff j) U π| ≤ 4 * (p : ℝ) * 1 * K :=
      le_of_not_gt fun he ↦ h (mem_filter.mpr ⟨mem_univ _, he⟩)
    have hm := mean_term_bound hK hU j
    rw [rowScore, threshold]
    rw [centered] at hs
    have ha := abs_sub_le (statistic (coeff j) U π)
      ((∑ h, coeff j h) * (∑ i, U i) / ((n + 1 : ℕ) : ℝ)) 0
    simp only [sub_zero] at ha
    linarith only [hs, hm, ha]
  refine ⟨hend _ h₀, hend _ hl, ?_⟩
  intro j
  rw [← centered_difference]
  have hs : |centered (difference j) U π| ≤ 4 * (p : ℝ) * gap j * K :=
    le_of_not_gt fun he ↦ hd j (mem_filter.mpr ⟨mem_univ _, he⟩)
  unfold threshold
  linarith only [hs, mul_nonneg hK (gap_pos j).le]

/-- Two end rows and `n` adjacent differences share one exceptional set. -/
theorem irregular_count {U : Fin (n + 1) → ℝ} {K : ℝ} (hK : 0 < K)
    (hU : ∑ i, U i ^ 2 ≤ K ^ 2) {p : ℕ} (hp : 0 < p) :
    2 ^ p * (irregular U (threshold p K)).card ≤
      (n + 2) * Fintype.card (Order (n + 1)) := by
  classical
  let L := tail (coeff 0) U (4 * (p : ℝ) * 1 * K)
  let R := tail (coeff (Fin.last n)) U (4 * (p : ℝ) * 1 * K)
  let T (j : Fin n) := tail (difference j) U (4 * (p : ℝ) * gap j * K)
  let N := Fintype.card (Order (n + 1))
  have hl : 2 ^ p * L.card ≤ N := tail_count (Nat.succ_pos n) zero_lt_one hK (coeff_bound 0) hU hp
  have hr : 2 ^ p * R.card ≤ N :=
    tail_count (Nat.succ_pos n) zero_lt_one hK (coeff_bound _) hU hp
  have ht (j : Fin n) : 2 ^ p * (T j).card ≤ N :=
    tail_count (Nat.succ_pos n) (gap_pos j) hK (adjacent_bound j) hU hp
  have hs : irregular U (threshold p K) ⊆ (L ∪ R) ∪ univ.biUnion T := by
    intro π hπ
    by_contra hn
    have hnot : π ∉ L ∧ π ∉ R ∧ ∀ j, π ∉ T j := by
      simpa only [mem_union, mem_biUnion, mem_univ, true_and, not_or, not_exists, and_assoc] using hn
    exact (mem_irregular.mp hπ) (regular_of_small hK.le hU p π hnot.1 hnot.2.1 hnot.2.2)
  calc
    _ ≤ 2 ^ p * (L.card + R.card + ∑ j, (T j).card) := by
      apply Nat.mul_le_mul_left
      exact (card_le_card hs).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
    _ ≤ N + N + ∑ _j : Fin n, N := by
      rw [Nat.mul_add, Nat.mul_add, mul_sum]
      exact Nat.add_le_add (Nat.add_le_add hl hr) (sum_le_sum fun j _ ↦ ht j)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      unfold N
      ring

/-- Moment order for an ambient size `N`. -/
def orderFor (N : ℕ) : ℕ := Nat.clog 2 (2 * N) * 92

/-- For a group of at most `N` tiles the failure probability is at most
`N⁻⁹¹`, leaving one factor of `N` for a union over groups. -/
theorem rare_count {U : Fin (n + 1) → ℝ} {K : ℝ} (hK : 0 < K)
    (hU : ∑ i, U i ^ 2 ≤ K ^ 2) {N : ℕ} (hn : n + 1 ≤ N) :
    N ^ 91 * (irregular U (threshold (orderFor N) K)).card ≤ Fintype.card (Order (n + 1)) := by
  have hp : 0 < orderFor N := Nat.mul_pos (Nat.clog_pos (by decide) (by omega)) (by decide)
  have hsize : (n + 2) * N ^ 91 ≤ 2 ^ orderFor N := by
    have h := Nat.le_pow_clog (b := 2) (by decide) (2 * N)
    rw [orderFor, pow_mul, pow_succ' (2 ^ Nat.clog 2 (2 * N)) 91]
    exact Nat.mul_le_mul (le_trans (by omega : n + 2 ≤ 2 * N) h)
      (Nat.pow_le_pow_left (le_trans (by omega : N ≤ 2 * N) h) _)
  have he := (Nat.mul_le_mul_right _ hsize).trans (irregular_count hK hU hp)
  rw [Nat.mul_assoc] at he
  exact Nat.le_of_mul_le_mul_left he (Nat.succ_pos _)

/-! ## Applying the bound to a group -/

theorem threshold_nonneg (p : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ threshold p K := by
  unfold threshold
  positivity

/-- The row identity is applied on the full uniform law before the split into
regular and exceptional orders. A common variation bound `H` suffices on the
exceptional set. -/
theorem permutation_bound {U : Fin (n + 1) → ℝ} {K H : ℝ} (hK : 0 < K) (hH : 0 ≤ H)
    (hU : ∑ i, U i ^ 2 ≤ K ^ 2) (hu : ∀ i, |U i| ≤ 1) {N : ℕ} (hn : n + 1 ≤ N)
    {D : Order (n + 1) → Fin (n + 2) → ℝ} (had : PrefixDecreases D)
    (hD : ∀ π j, 0 ≤ D π j) (hv : ∀ π, ∑ j, |decrease (D π) j| ≤ H) :
    (∑ π : Order (n + 1), ∑ j, decrease (D π) j * U (π j)) ≤
      threshold (orderFor N) K * (∑ π, slackCost (D π)) +
        (Fintype.card (Order (n + 1)) : ℝ) * H / (N : ℝ) ^ 90 := by
  let B := threshold (orderFor N) K
  let E := irregular U B
  have hp (π : Order (n + 1)) :
      ∑ j, decrease (D π) j * rowScore U π j ≤
        B * slackCost (D π) + if π ∈ E then (N : ℝ) * H else 0 := by
    apply le_trans (le_abs_self _)
    by_cases he : π ∈ E
    · rw [ite_eq_left he]
      refine le_trans (exceptional_bound hu π) ?_
      have hn' : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hn
      have hv' := mul_le_mul_of_nonneg_left (hv π) (Nat.cast_nonneg (α := ℝ) (n + 1))
      exact (hv'.trans (mul_le_mul_of_nonneg_right hn' hH)).trans
        (le_add_of_nonneg_left (mul_nonneg (threshold_nonneg _ hK.le) (slackCost_nonneg (hD π))))
    · rw [ite_eq_right he, add_zero]
      exact regular_bound (hD π) (by_contra fun h ↦ he (mem_irregular.mpr h))
  rw [average_decreases D had U]
  refine le_trans (sum_le_sum fun π _ ↦ hp π) ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (subset_univ E), sum_const, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : (N : ℝ) ^ 91 * E.card ≤ (Fintype.card (Order (n + 1)) : ℝ) := by
    exact_mod_cast rare_count hK hU hn
  rw [le_div_iff₀ (pow_pos hn' _)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he hH)

variable {Ω : Type*}

/-- The cost of the deterministic positive combination of insertion slacks
under a finite input law. The budget is required separately at every cut. -/
theorem slackCost_bound (S : Finset Ω) (p : Ω → ℝ) (D : Ω → Fin (n + 2) → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (h : ∀ j, ∑ o ∈ S, p o * D o j ≤ L) :
    (∑ o ∈ S, p o * slackCost (D o)) ≤
      (2 + 4 * ((Nat.clog 2 n : ℝ) + 1)) * L := by
  simp only [slackCost, mul_add (p _), sum_add_distrib, mul_sum]
  rw [sum_comm (s := S) (t := univ (α := Fin n)), add_mul]
  refine add_le_add ?_ ?_
  · rw [two_mul]
    exact add_le_add (h _) (h _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (gap_sum n) hL)
    rw [sum_mul]
    refine sum_le_sum ?_
    intro j _
    simp only [← mul_assoc, ← sum_mul]
    rw [mul_comm (gap j)]
    exact mul_le_mul_of_nonneg_right (h _) (gap_pos j).le

/-- The finite pressure inequality for one group, with the other groups
held fixed. `L π` may depend on the public orders. Each cut has its own
posterior expectation and all cuts for the order are bounded by `L π`. -/
theorem group_bound (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (U : Ω → Fin (n + 1) → ℝ) (D : Ω → Order (n + 1) → Fin (n + 2) → ℝ)
    (H : Ω → ℝ) (L : Order (n + 1) → ℝ) {N : ℕ} (hn : n + 1 ≤ N)
    {K : ℝ} (hK : 0 < K) (hH : ∀ o ∈ S, 0 ≤ H o) (hL : ∀ π, 0 ≤ L π)
    (hU : ∀ o ∈ S, ∑ i, U o i ^ 2 ≤ K ^ 2) (hu : ∀ o ∈ S, ∀ i, |U o i| ≤ 1)
    (had : ∀ o ∈ S, PrefixDecreases (D o))
    (hD : ∀ o ∈ S, ∀ π j, 0 ≤ D o π j)
    (hv : ∀ o ∈ S, ∀ π, ∑ j, |decrease (D o π) j| ≤ H o)
    (hbudget : ∀ π j, ∑ o ∈ S, p o * D o π j ≤ L π) :
    (∑ o ∈ S, p o * ∑ π : Order (n + 1), ∑ j, decrease (D o π) j * U o (π j)) ≤
      threshold (orderFor N) K * (2 + 4 * ((Nat.clog 2 n : ℝ) + 1)) * (∑ π, L π) +
        (Fintype.card (Order (n + 1)) : ℝ) * (∑ o ∈ S, p o * H o) / (N : ℝ) ^ 90 := by
  have ht := sum_le_sum (s := S) (fun o ho ↦ mul_le_mul_of_nonneg_left
    (permutation_bound hK (hH o ho) (hU o ho) (hu o ho) hn (had o ho) (hD o ho) (hv o ho))
    (hp o ho))
  refine le_trans ht ?_
  simp only [mul_add (p _), sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp_rw [mul_left_comm _ (threshold (orderFor N) K)]
    rw [← mul_sum, mul_assoc]
    simp only [mul_sum _ _ (p _)]
    rw [sum_comm]
    apply mul_le_mul_of_nonneg_left _ (threshold_nonneg _ hK.le)
    rw [mul_sum]
    exact sum_le_sum fun π _ ↦ slackCost_bound S p (fun o ↦ D o π) (hL π) (hbudget π)
  · rw [div_eq_mul_inv, mul_sum, sum_mul]
    exact le_of_eq (sum_congr rfl fun o _ ↦ by ring)

end SFM.PermutationClock

end
