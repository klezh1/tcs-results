module

public import Sketch.Hide

/-!
The exponential moment of the number of marks in a query.
The product expansion counts labels exactly, without a probability space.
-/

@[expose] public section
namespace Sketch.Lower
open Finset
open scoped Classical
noncomputable section

variable {m K : ℕ}

private def hit (X : Finset (Point m K)) (i : Fin m) (j : Fin K) : ℕ :=
  if (i, j) ∈ X then 1 else 0

private theorem count_all (X : Finset (Point m K)) :
    (∑ i, ∑ j, hit X i j) = X.card := by
  rw [← sum_product']
  change (∑ z ∈ (univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin K)),
    if z ∈ X then 1 else 0) = X.card
  rw [← card_filter]
  congr 1
  ext z
  simp

private theorem count_marked (X : Finset (Point m K)) (l : Label m K) :
    (X ∩ marked l).card = ∑ i, hit X i (l i) := by
  rw [inter_comm, ← filter_mem_eq_inter, marked, filter_image,
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_filter]
  rfl

private theorem count_labels (m K : ℕ) :
    Fintype.card (Label m K) = K ^ m := by
  have h := Fintype.prod_sum (κ := fun _ : Fin m => Fin K) (fun _ _ => (1 : ℕ))
  simpa [Label] using h.symm

private theorem moment_product (X : Finset (Point m K)) :
    (∑ l : Label m K, (2 : ℕ) ^ (X ∩ marked l).card) =
      ∏ i, (K + ∑ j, hit X i j) := by
  calc
    _ = ∑ l : Label m K, ∏ i, (2 : ℕ) ^ hit X i (l i) := by
      apply sum_congr rfl
      intro l _
      rw [count_marked, prod_pow_eq_pow_sum]
    _ = ∏ i, ∑ j, (2 : ℕ) ^ hit X i j :=
      (Fintype.prod_sum (κ := fun _ : Fin m => Fin K)
        (fun i j => (2 : ℕ) ^ hit X i j)).symm
    _ = _ := by
      apply prod_congr rfl
      intro i _
      have he (j : Fin K) : (2 : ℕ) ^ hit X i j = 1 + hit X i j := by
        by_cases hj : (i, j) ∈ X <;> simp [hit, hj]
      simp_rw [he]
      rw [sum_add_distrib]
      simp

private theorem bernoulli (t : ℚ) (ht : 0 ≤ 1 + t) (n : ℕ) :
    1 + n * t ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih ht)
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (sq_nonneg t)]

/-- Bernoulli at a negative increment bounds a reciprocal power. -/
private theorem power_bound (hk : 1 ≤ K) : (1 + (1 : ℚ) / K) ^ K ≤ 4 := by
  have hk1 : 1 ≤ (K : ℚ) := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  let t : ℚ := 1 / (2 * K)
  have ht : 0 ≤ t := by unfold t; positivity
  have hsmall : t ≤ 1 := (div_le_one (by positivity : (0 : ℚ) < 2 * K)).mpr (by linarith)
  have hp : 0 ≤ 1 + t := by linarith
  have hm : 0 ≤ 1 - t := by linarith
  have half : (1 : ℚ) / 2 ≤ (1 - t) ^ K := by
    have hkt : (K : ℚ) * t = 1 / 2 := by unfold t; field_simp
    have h := bernoulli (-t) (by linarith) K
    rw [← sub_eq_add_neg] at h
    linarith only [h, hkt]
  have hpq : (1 + t) ^ K * (1 - t) ^ K ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hp hm) (by linarith only [sq_nonneg t])
  have htwo : (1 + t) ^ K ≤ 2 := by
    have h := (mul_le_mul_of_nonneg_left half (pow_nonneg hp K)).trans hpq
    linarith only [h]
  have hstep : 1 + (1 : ℚ) / K ≤ (1 + t) ^ 2 := by
    have ht' : 2 * t = (1 : ℚ) / K := by unfold t; field_simp
    linarith only [ht', sq_nonneg t]
  calc
    _ ≤ ((1 + t) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) hstep _
    _ = ((1 + t) ^ K) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2 : ℚ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hp K) htwo _
    _ = 4 := by norm_num

private theorem product_bound {ι : Type} (hk : 1 ≤ K) (a : ι → ℕ) (s : Finset ι) :
    (↑(∏ i ∈ s, (K + a i)) : ℚ) ≤
      (K : ℚ) ^ s.card * (1 + (1 : ℚ) / K) ^ (∑ i ∈ s, a i) := by
  have hk0 : 0 < (K : ℚ) := by exact_mod_cast hk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' : (↑(K + a i) : ℚ) ≤ (K : ℚ) * (1 + (1 : ℚ) / K) ^ a i := by
      calc
        _ = (K : ℚ) * (1 + (a i : ℚ) * (1 / K)) := by
          rw [Nat.cast_add]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (bernoulli _ (by positivity) _) hk0.le
    rw [prod_insert hi, Nat.cast_mul, card_insert_of_notMem hi, sum_insert hi]
    refine (mul_le_mul hi' ih (by positivity) (by positivity)).trans ?_
    rw [pow_succ, pow_add]
    exact le_of_eq (by ring)

theorem marked_moment {J K : ℕ} (hk : 1 ≤ K)
    (X : Finset (Point (K * J) K)) (hx : X.card = K * J) :
    (∑ l : Label (K * J) K, (2 : ℕ) ^ (X ∩ marked l).card) ≤
      Fintype.card (Label (K * J) K) * 4 ^ J := by
  rw [moment_product, count_labels]
  apply (Nat.cast_le (α := ℚ)).mp
  have h := product_bound hk (fun i => ∑ j, hit X i j) univ
  rw [card_univ, Fintype.card_fin, count_all, hx, pow_mul (1 + (1 : ℚ) / K)] at h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (power_bound hk) J) (by positivity))

end
end Sketch.Lower
