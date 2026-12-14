module

public import JRP.OracleDefs

/-!
For a fixed calendar, the number of jobs is linear in the copy parameter.
An elementary power bound absorbs both polynomially many queries and
one extra query per date to verify the returned schedule.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
noncomputable section

private theorem square_le_exp {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    nlinarith only [hk, Nat.mul_le_mul_left k hk, ih]

/-- Choose a power of two for the number of copies, then compare exponents. -/
private theorem polynomial_bound (K d : ℕ) :
    ∃ r : ℕ, 0 < r ∧ K * r^d ≤ 2^r := by
  let k := K + d + 4
  have hk : 4 ≤ k := Nat.le_add_left _ _
  have he : K + k*d ≤ 2^k := calc
    _ ≤ k*K + k*d := Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
    _ = k * (K+d) := (Nat.mul_add ..).symm
    _ ≤ k*k := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ ≤ _ := square_le_exp hk
  refine ⟨2^k, Nat.two_pow_pos _, ?_⟩
  calc
    _ ≤ 2^K * (2^k)^d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(K+k*d) := by rw [Nat.pow_add 2 K (k*d), Nat.pow_mul 2 k d]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

/-- The disagreement budget covers a polynomial query bound and the output. -/
theorem enough_copies (q c d : ℕ) :
    ∃ r : ℕ, 0 < r ∧
      2 * (c * (1 + (jobs q r).card + calT q)^d + calT q) *
        ((family q).card * calT q) ≤ 2^r := by
  let t := calT q
  let a := (atoms t q).card * (t*q*((family q).card+1))
  let p := (family q).card * t
  obtain ⟨r, hr, hb⟩ := polynomial_bound (2 * (c * (1+a+t)^d + t) * p) d
  refine ⟨r, hr, le_trans ?_ hb⟩
  have hj : (jobs q r).card = a*r := by
    unfold jobs copies a t
    rw [card_product, card_range]
    ring
  have hs : 1 + a*r + t ≤ (1+a+t) * r := by
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right 1 hr) le_rfl)
      (Nat.le_mul_of_pos_right t hr)
  have hp := Nat.pow_le_pow_left hs d
  rw [Nat.mul_pow] at hp
  rw [hj]
  change 2 * (c * (1+a*r+t)^d + t) * p ≤ _
  calc
    _ ≤ 2 * (c * ((1+a+t)^d * r^d) + t * r^d) * p :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ hp) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hr))))
    _ = _ := by ring

end
end JRP.Oracle
