module

public import JRP.Labels

/-!
A uniform bound on the number of labelings with an overloaded bucket.
All exponential moments are finite sums with denominators cleared.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

private theorem power_step {q i : ℕ} (hi : i ≤ q) :
    (q-i) * (q+1)^i ≤ q^(i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (q-(i+1)) * (q+1) ≤ (q-i) * q := by
      rw [show q-i = q-(i+1)+1 by omega, Nat.mul_add, Nat.add_mul]
      omega
    calc
      _ = (q-(i+1)) * (q+1) * (q+1)^i := by rw [pow_succ]; ring
      _ ≤ (q-i) * q * (q+1)^i := Nat.mul_le_mul_right _ h
      _ = (q-i) * (q+1)^i * q := by ring
      _ ≤ q^(i+1) * q := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := (pow_succ _ _).symm

/-- Split the exponent into two halves and the remainder. Each part
increases the moment by a factor of at most two. -/
private theorem power_block {q : ℕ} (hq : 2 ≤ q) : (q+1)^q ≤ 8 * q^q := by
  have half (i : ℕ) (hi : 2*i ≤ q) : (q+1)^i ≤ 2 * q^i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    calc
      _ ≤ 2 * (q-i) * (q+1)^i := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 * q^(i+1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (power_step (by omega))
      _ = _ := by rw [pow_succ]; ring
  have h := half (q/2) (by omega)
  have e := half (q%2) (by omega)
  have hq' : q/2 + q/2 + q%2 = q := by omega
  calc
    _ = (q+1)^(q/2) * (q+1)^(q/2) * (q+1)^(q%2) := by
      rw [← pow_add, ← pow_add, hq']
    _ ≤ (2 * q^(q/2)) * (2 * q^(q/2)) * (2 * q^(q%2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul h h) e
    _ = 8 * (q^(q/2) * q^(q/2) * q^(q%2)) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, hq']

private theorem power_bound {q r n : ℕ} (hq : 2 ≤ q) (hn : n ≤ q*r) :
    (q+1)^n ≤ 8^r * q^n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(q*r-n) from Nat.pow_pos (by omega))
  calc
    _ ≤ (q+1)^n * (q+1)^(q*r-n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = ((q+1)^q)^r := by rw [← pow_add, Nat.add_sub_of_le hn, pow_mul]
    _ ≤ (8 * q^q)^r := Nat.pow_le_pow_left (power_block hq) _
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hn]

private def moment (J U : Finset Job) (t : ℕ) : ℕ :=
  ∑ l ∈ labels J, 2^(bucket U l t).card

/-- On adding a copy, at most one of its possible labels doubles the
summand. The other labels leave the bucket unchanged. -/
private theorem moment_step {J U : Finset Job} {j : Job}
    (hj : j ∈ J) (hnew : j ∉ U) (t : ℕ) :
    j.1.card * moment J (insert j U) t ≤ (j.1.card+1) * moment J U t := by
  unfold moment
  rw [label_fibre hj, Finset.mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hnot : j ∉ bucket U l t := fun h => hnew (mem_filter.mp h).1
  have hchange (x : ℕ) :
      2^(bucket (insert j U) (Function.update l j x) t).card =
        2^(bucket U l t).card + (if x = t then 2^(bucket U l t).card else 0) := by
    have hold : bucket U (Function.update l j x) t = bucket U l t := by
      apply filter_congr
      intro k hk
      have hkj : k ≠ j := fun he => hnew (he ▸ hk)
      rw [Function.update_of_ne hkj]
    unfold bucket at hold hnot ⊢
    rw [filter_insert, Function.update_self, hold]
    by_cases hx : x = t
    · rw [ite_eq_left hx, card_insert_of_notMem hnot, pow_succ, ite_eq_left hx]
      omega
    · rw [ite_eq_right hx, ite_eq_right hx, Nat.add_zero]
  simp_rw [hchange]
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, sum_ite_eq', Nat.add_mul, Nat.one_mul]
  split <;> simp

private theorem moment_bound {q r : ℕ} {U : Finset Job} (hu : U ⊆ jobs q r) (t : ℕ) :
    q^U.card * moment (jobs q r) U t ≤ (q+1)^U.card * (labels (jobs q r)).card := by
  induction U using Finset.induction_on with
  | empty => simp [moment, bucket]
  | insert j U hnew ih =>
    obtain ⟨hj, hU⟩ := insert_subset_iff.mp hu
    have hcard : j.1.card = q := (mem_atoms.mp (mem_product.mp hj).1).2
    have hs := moment_step hj hnew t
    rw [hcard] at hs
    rw [card_insert_of_notMem hnew, pow_succ, pow_succ, Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ hs).trans ?_
    rw [Nat.mul_left_comm, Nat.mul_comm ((q+1)^U.card), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih hU)

/-- For a fixed set of at most `qr` jobs and a fixed date, at most a
`2^(-r)` fraction of labelings put more than `4r` of those jobs there. -/
theorem label_tail {q r : ℕ} {U : Finset Job} (hq : 2 ≤ q)
    (hu : U ⊆ jobs q r) (hn : U.card ≤ q*r) (t : ℕ) :
    2^r * (∑ l ∈ labels (jobs q r), ind (4*r < (bucket U l t).card)) ≤
      (labels (jobs q r)).card := by
  have hm : moment (jobs q r) U t ≤ 8^r * (labels (jobs q r)).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q^U.card from Nat.pow_pos (by omega))
    refine (moment_bound hu t).trans ?_
    refine (Nat.mul_le_mul_right _ (power_bound hq hn)).trans_eq ?_
    rw [Nat.mul_comm (8^r) (q^U.card), Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^r from Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc, ← mul_pow, show (8 : ℕ)*2 = 2^4 by decide, ← pow_mul, Finset.mul_sum]
  refine le_trans ?_ hm
  refine sum_le_sum fun l _ => ?_
  unfold ind
  split
  · next h =>
    rw [Nat.mul_one]
    exact Nat.pow_le_pow_right (by decide) h.le
  · simp

end
end JRP.Oracle
