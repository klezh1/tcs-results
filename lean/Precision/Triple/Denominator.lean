module

public import Precision.Triple.Certificates

/-!
The reduced denominator of nine times the optimum is exactly the
recurrence term. We also compute the reduced denominator of the
optimum itself and obtain a lower bound with a base larger than √2.
-/

@[expose] public section
namespace Precision.Triple

variable {h : ℕ}

theorem scaled_den (hh : 6 ≤ h) : (9 * value h).den = D h := by
  rw [value_formula hh, Rat.natCast_add_den]
  rcases neg_one_pow_eq_or ℚ (h+1) with hs | hs
  · rw [hs, one_div, Rat.inv_natCast_den_of_pos (D_pos _)]
  · rw [hs, neg_div, one_div, Rat.neg_den, Rat.inv_natCast_den_of_pos (D_pos _)]

theorem scaled_num (hh : 6 ≤ h) :
    (9 * value h).num = ((3*h+29 : ℕ) : ℤ) * D h + (-1 : ℤ)^(h+1) := by
  have hd := Dq_pos h
  have eq : ((9 * value h).num : ℚ) / D h =
      ((3*h+29 : ℕ) : ℚ) + (-1 : ℚ)^(h+1) / D h := by
    rw [← value_formula hh, ← scaled_den hh, Rat.num_div_den]
  apply (Int.cast_injective (α := ℚ))
  push_cast at eq ⊢
  field_simp at eq
  linarith

theorem denominator_dvd (hh : 6 ≤ h) : D h ∣ (value h).den := by
  have eq := Rat.mul_den_dvd 9 (value h)
  rw [scaled_den hh, show (9 : ℚ).den = 1 by rfl, one_mul] at eq
  exact eq

theorem denominator_formula (hh : 6 ≤ h) :
    (value h).den = (9 * D h) / Nat.gcd 9
      (((3*h+29 : ℕ) : ℤ) * D h + (-1 : ℤ)^(h+1)).natAbs := by
  have he : (value h).den = ((1 / 9 : ℚ) * (9 * value h)).den := by
    congr 1
    ring
  have hd : (1 / 9 : ℚ).den = 9 := by
    rw [one_div]
    exact Rat.inv_natCast_den_of_pos (show 0 < 9 by decide)
  have hn : (1 / 9 : ℚ).num = 1 := by
    rw [one_div]
    exact Rat.inv_natCast_num_of_pos (show 0 < 9 by decide)
  rw [Rat.mul_den, hd, hn, one_mul, Nat.gcd_comm,
    Nat.Coprime.gcd_mul_right_cancel 9 (9 * value h).reduced.symm,
    scaled_den hh, scaled_num hh] at he
  exact he

theorem denominator_lower (hh : 6 ≤ h) : D h ≤ (value h).den :=
  Nat.le_of_dvd (value h).den_pos (denominator_dvd hh)

/-- The base may be chosen up to and including the positive root
of the cubic. The count of edges is h + 8. -/
theorem exponential {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hh : 6 ≤ h) {t : R} (ht : 1 ≤ t) (hc : t^3 ≤ t^2 + 1) :
    t^(h-2) ≤ ((value h).den : R) := by
  have ht0 := lt_of_lt_of_le zero_lt_one ht
  have hge : t^(h-2) ≤ (D h : R) := by
    apply le_of_mul_le_mul_left _ (pow_pos ht0 2)
    rw [← pow_add, show 2+(h-2) = h by omega]
    exact geometric ht hc h
  exact hge.trans (by exact_mod_cast denominator_lower hh)

theorem rational_base (hh : 6 ≤ h) :
    (2 : ℚ) < (73/50 : ℚ)^2 ∧ (73/50 : ℚ)^(h-2) ≤ (value h).den :=
  ⟨by norm_num, exponential hh (by norm_num) (by norm_num)⟩

/-- Successive two-step increments at least double D away from its
constant initial segment. -/
theorem two_step (j : ℕ) (hj : 3 ≤ j) : 2 * D j ≤ D (j+2) := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3, by omega⟩
  have h₁ := D_step k
  have h₂ : D (k+4) = D (k+3) + D (k+1) := D_step (k+1)
  have h₃ : D (k+5) = D (k+4) + D (k+2) := D_step (k+2)
  have hm := D_mono (show k ≤ k+1 by omega)
  change 2 * D (k+3) ≤ D (k+5)
  omega

/- Compute the two base cases together in linear time by carrying
three consecutive terms. This proof uses kernel reduction only. -/
private def block : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,1)
  | j+1 => let (a,b,c) := block j; (b,c,c+a)

private theorem block_eq (j : ℕ) : block j = (D j, D (j+1), D (j+2)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [block, ih]
    exact congrArg (fun u => (D (j+1), D (j+2), u)) (D_step j).symm

private theorem base_pair : D 92 = 1145588046254325 ∧ D 93 = 1678940884172251 := by
  have eq : block 92 = (1145588046254325,1678940884172251,2460607459864596) := by decide
  rw [block_eq, Prod.mk.injEq, Prod.mk.injEq] at eq
  exact ⟨eq.1, eq.2.1⟩

/-- A direct finite comparison with the proposed base √2. -/
theorem above_sqrt_two (hh : 92 ≤ h) : 2^(h+8) < D h ^ 2 := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    rcases (show h = 92 ∨ h = 93 ∨ 94 ≤ h by omega) with rfl | rfl | hlarge
    · rw [base_pair.1]
      norm_num
    · rw [base_pair.2]
      norm_num
    · obtain ⟨j,rfl⟩ : ∃ j, h = j+2 := ⟨h-2, by omega⟩
      calc
        2^(j+2+8) = (2 : ℕ)^2 * 2^(j+8) := by
          rw [← pow_add, show 2+(j+8) = j+2+8 by omega]
        _ < 2^2 * D j ^ 2 := Nat.mul_lt_mul_of_pos_left (ih j (by omega) (by omega)) (by decide)
        _ = (2 * D j)^2 := (mul_pow _ _ _).symm
        _ ≤ D (j+2) ^ 2 := Nat.pow_le_pow_left (two_step j (by omega)) _

theorem denominator_strict (hh : 92 ≤ h) :
    2^(h+8) < (value h).den ^ 2 :=
  (above_sqrt_two hh).trans_le (Nat.pow_le_pow_left (denominator_lower (by omega)) _)

end Precision.Triple
