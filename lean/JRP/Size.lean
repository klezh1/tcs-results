module

public import JRP.Calendar

/-!
Size of the calendar when the radix and the depth are both one more
than the length of the selector domain. The bounds use natural powers.
-/

@[expose] public section

namespace JRP
noncomputable section

def baseD (q : ℕ) : ℕ := dom (2*q) ((2*q)^5)
def calT (q : ℕ) : ℕ := horizon (baseD q) (baseD q)

/-- The extra unit for the radix fits in the double exponential bound. -/
private theorem radix_bound {m : ℕ} (hm : 2 ≤ m) :
    dom m (m^5) + 1 ≤ 2^(2^(5*m)) := by
  have h : m < 2^m := Nat.lt_two_pow_self
  have he : 2 + m*5 * 2^m ≤ 2^(5*m) := calc
    _ ≤ (2 + m*5) * 2^m := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos m)) le_rfl
    _ ≤ 2^(m+3) * 2^m := by
      apply Nat.mul_le_mul_right
      rw [Nat.pow_add, show (2:ℕ)^3 = 8 by rfl]
      omega
    _ = 2^(m+3+m) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < (m^5)^(2^m) := Nat.pow_pos (Nat.pow_pos (by omega))
  calc
    _ ≤ 2^2 * (m^5)^(2^m) := by
      unfold dom
      rw [show (2:ℕ)^2 = 4 by rfl]
      omega
    _ ≤ 2^2 * ((2^m)^5)^(2^m) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left h.le _) _)
    _ = 2^(2 + m*5 * 2^m) := by
      rw [Nat.pow_add, Nat.pow_mul 2 (m*5), Nat.pow_mul 2 m]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

/-- A radix `x` with `x` digits gives at most `2^(x*x)` dates. -/
private theorem horizon_bound {x k : ℕ} (hx : x ≤ 2^(2^k)) :
    x^x ≤ 2^(2^(2^(k+1))) := by
  calc
    _ ≤ (2^x)^x := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(x*x) := (Nat.pow_mul ..).symm
    _ ≤ 2^(2^(2^k) * 2^(2^k)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hx hx)
    _ = _ := by rw [← Nat.pow_add, Nat.pow_succ', Nat.two_mul]

theorem calT_bound {q : ℕ} (hq : 2 ≤ q) : calT q ≤ 2^(2^(2^(20*q))) := by
  have hx : baseD q + 1 ≤ 2^(2^(5*(2*q))) := radix_bound (by omega)
  refine (horizon_bound hx).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem calT_lower {q : ℕ} (hq : 2 ≤ q) : 2*q ≤ calT q := by
  calc
    2*q = (2*q)^1 := (Nat.pow_one _).symm
    _ ≤ (2*q)^5 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ ((2*q)^5)^(2^(2*q)) := Nat.le_pow (Nat.two_pow_pos _)
    _ ≤ baseD q := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ baseD q + 1 := Nat.le_succ _
    _ ≤ calT q := Nat.le_pow (Nat.succ_pos _)

end
end JRP
