module

public import JRP.Common

/-!
Summing the loss from later mark cells, using integer counts only.
The residual term in `geom_aux` is exactly the tail of the weighted
geometric series after multiplying through by a common power of two.
-/

@[expose] public section

namespace JRP
open Finset

private theorem geom_aux (j A : ℕ) (y : ℕ → ℕ) (n : ℕ) (hn : j < n)
    (h : ∀ l ∈ Ioo j n, 2 ^ (l-j-1) * y l ≤ A) :
    2 ^ (n-j-1) * (∑ l ∈ Ioo j n, (l-j) * y l) + 2 * (n-j+1) * A ≤
    4 * 2 ^ (n-j-1) * A := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hj : j < n
    · have hi : Ioo j (n+1) = insert n (Ioo j n) := by
        ext i
        simp only [mem_Ioo, mem_insert]
        omega
      have ht := h n (by simp [hj])
      have hs := ih hj (by
        intro l hl
        apply h
        rw [hi]
        exact mem_insert_of_mem hl)
      have hn' : n+1-j = n-j+1 := by omega
      have hp : n+1-j-1 = (n-j-1)+1 := by omega
      rw [hi, sum_insert (by simp), hp, pow_succ, hn']
      have hw := Nat.mul_le_mul_left (2 * (n-j)) ht
      nlinarith only [hs, hw]
    · have he : n = j := by omega
      subst n
      have hz : Ioo j (j+1) = ∅ := by
        ext l
        simp only [mem_Ioo, notMem_empty, iff_false]
        omega
      simp [hz]

theorem geometric_charge (j n A : ℕ) (y : ℕ → ℕ)
    (h : ∀ l ∈ Ioo j n, 2 ^ (l-j-1) * y l ≤ A) :
    (∑ l ∈ Ioo j n, (l-j) * y l) ≤ 4 * A := by
  by_cases hn : j < n
  · have hs := geom_aux j A y n hn h
    have ht : 2 ^ (n-j-1) * (∑ l ∈ Ioo j n, (l-j) * y l) ≤
        2 ^ (n-j-1) * (4 * A) := by
      rw [← mul_assoc, mul_comm _ 4]
      exact le_trans (Nat.le_add_right _ _) hs
    exact Nat.le_of_mul_le_mul_left ht (by positivity)
  · have hz : Ioo j n = ∅ := by
      ext l
      simp only [mem_Ioo, notMem_empty, iff_false]
      omega
    simp [hz]

/-- Each fixed first-appearance index pays for all the later cells. -/
theorem later_charge (m B j A T : ℕ) (x y : ℕ → ℕ)
    (hp : ∀ l ∈ Ioo j (m-1), B * x l ≤ B * y l + 2*m*T)
    (hc : ∀ l ∈ Ioo j (m-1), 2^(l-j-1) * y l ≤ A) :
    B * (∑ l ∈ Ioo j (m-1), (l-j) * x l) ≤
      B * (4*A) + 2 * m^3 * T := by
  have hcd : (Ioo j (m-1)).card ≤ m := by
    calc
      _ ≤ (range m).card := by
        apply card_le_card
        intro a ha
        rw [mem_Ioo] at ha
        rw [mem_range]
        omega
      _ = _ := card_range m
  calc
    _ = ∑ l ∈ Ioo j (m-1), B * ((l-j) * x l) := mul_sum ..
    _ ≤ ∑ l ∈ Ioo j (m-1), (B * ((l-j) * y l) + m * (2*m*T)) := by
      apply sum_le_sum
      intro l hl
      have hlj : l-j ≤ m := by
        rw [mem_Ioo] at hl
        omega
      have h1 := Nat.mul_le_mul_left (l-j) (hp l hl)
      have h2 := Nat.mul_le_mul_right (2*m*T) hlj
      nlinarith only [h1, h2]
    _ = B * (∑ l ∈ Ioo j (m-1), (l-j) * y l) +
         (Ioo j (m-1)).card * (m * (2*m*T)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ B * (4*A) + m * (m * (2*m*T)) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (geometric_charge j _ A y hc))
        (Nat.mul_le_mul_right _ hcd)
    _ = _ := by ring

end JRP
