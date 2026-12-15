module

public import SFM.Budget

/-!
# Integer roots for the grid of physical coefficients

Pad to the next perfect power of degree 32,000,000. Bernoulli's inequality
shows that the padded size is at most twice the original for all sufficiently
large inputs. One step of the four-step allowance in the expected ledger
covers this change, including the ceiling of the actual hard query limit.
-/

@[expose] public section
namespace SFM.FiniteMenu.Padding
open Budget
open scoped Classical
noncomputable section

theorem root_bound {a k : ℕ} (hk : 1 ≤ k) (ha : 2 * a ≤ k) :
    k ^ a ≤ 2 * (k - 1) ^ a := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := zero_lt_one.trans_le h
  have hemi : (a : ℝ) / k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp (by norm_num)]
    rw [one_mul, mul_comm]
    exact_mod_cast ha
  have hx : (-2 : ℝ) ≤ -(k : ℝ)⁻¹ := by
    linarith [inv_le_one_of_one_le₀ h]
  have hb : (1 : ℝ) / 2 ≤ (1 + -(k : ℝ)⁻¹)^a := by
    apply le_trans _ (one_add_mul_le_pow hx a)
    rw [mul_neg, ← div_eq_mul_inv]
    linarith
  have he : (1 + -(k : ℝ)⁻¹) = ((k : ℝ) - 1) / k := by
    rw [sub_div, div_self hp.ne', one_div, sub_eq_add_neg]
  rw [he, div_pow] at hb
  have hu := (div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) (pow_pos hp a)).mp hb
  rw [one_mul, mul_comm _ (2 : ℝ), ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hk] at hu
  exact_mod_cast hu

theorem next_power {a : ℕ} (ha : 0 < a) (K : ℕ) (hK : 2 * a ≤ K) :
    ∃ N, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, K < k ∧ n ≤ k ^ a ∧ k ^ a ≤ 2 * n := by
  refine ⟨K ^ a + 1, ?_⟩
  intro n hn
  have hp : 1 ≤ n := (show 1 ≤ K ^ a + 1 from Nat.succ_pos _).trans hn
  have hex : ∃ k : ℕ, n ≤ k ^ a :=
    ⟨n, by simpa using pow_le_pow_right₀ hp ha⟩
  let k := Nat.find hex
  have hnk : n ≤ k ^ a := Nat.find_spec hex
  have hk : K < k := lt_of_not_ge fun h =>
    not_lt_of_ge (hnk.trans (Nat.pow_le_pow_left h a)) hn
  have hpos : 1 ≤ k := (show 1 ≤ K + 1 from Nat.succ_pos K).trans hk
  have hprev : (k-1)^a < n := lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))
  exact ⟨k, hk, hnk, (root_bound hpos (hK.trans hk.le)).trans
    (Nat.mul_le_mul_left 2 hprev.le)⟩

theorem power_grid {a : ℕ} (ha : 0 < a) {b : ℝ} (hb : 0 ≤ b) (i : ℤ) :
    (b ^ a) ^ ((i : ℝ) / a) = b ^ i := by
  have he : (a : ℝ) * ((i : ℝ) / a) = (i : ℝ) :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ha.ne')
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb, he, Real.rpow_intCast]

def cap (n : ℕ) : ℕ := ⌈(n : ℝ) ^ ((2 : ℝ) - 1 / 1000000)⌉₊

/-- The padded table has m elements, and the query budget always uses n. -/
structure Size (n : ℕ) where
  m : ℕ
  k : ℕ
  le : n ≤ m
  twice : m ≤ 2 * n
  root : m = k ^ 32000000
  large : 32 ≤ k

namespace Size
variable {n : ℕ} (D : Size n)

theorem pos : 0 < D.k := lt_of_lt_of_le (by decide) D.large

theorem one_le : (1 : ℝ) ≤ D.m := by
  have h : 0 < D.m := D.root.symm ▸ pow_pos D.pos _
  exact_mod_cast h

theorem grid (i : ℤ) :
    (D.m : ℝ) ^ ((i : ℝ) / 32000000) = (D.k : ℝ) ^ i := by
  rw [D.root, Nat.cast_pow]
  exact power_grid (a := 32000000) (by decide) (Nat.cast_nonneg _) i |>.trans rfl

def scale : Scale where
  n := D.m
  one_le := D.one_le
  step := by
    have he := D.grid 1
    rw [Int.cast_one, zpow_one] at he
    rw [he]
    exact_mod_cast D.large

theorem rational (i : ℤ) : D.scale.p i = ((D.k : ℚ) ^ i : ℚ) := by
  rw [Rat.cast_zpow, Rat.cast_natCast]
  exact D.grid i

theorem depth : D.scale.p 63999967 ≤ cap n := by
  have h4 : (4 : ℝ) ≤ D.scale.p 1 := by
    have he := D.grid 1
    rw [zpow_one] at he
    exact he.ge.trans' (by exact_mod_cast (show 4 ≤ D.k from le_trans (by decide) D.large))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hu : D.scale.n ≤ 2 * (n : ℝ) := by
    change (D.m : ℝ) ≤ 2 * n
    exact_mod_cast D.twice
  let e : ℝ := 2 - 1 / 1000000
  have he : (2 : ℝ) ^ e ≤ 4 := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show e ≤ (2:ℝ) by unfold e; norm_num))
    norm_num
  refine le_trans ?_ (Nat.le_ceil ((n : ℝ) ^ e))
  apply le_of_mul_le_mul_left _ (D.scale.positive 1)
  rw [D.scale.mul, show (1 : ℤ) + 63999967 = 63999968 by decide, D.scale.cap]
  refine (Real.rpow_le_rpow (zero_le_one.trans D.scale.one_le) hu
    (show 0 ≤ e by unfold e; norm_num)).trans ?_
  rw [Real.mul_rpow (by norm_num) hn]
  exact mul_le_mul_of_nonneg_right (he.trans h4) (Real.rpow_nonneg hn _)

end Size

theorem exists_size (K : ℕ) :
    ∃ N, ∀ n : ℕ, N ≤ n → ∃ D : Size n, K ≤ D.k := by
  obtain ⟨N,hN⟩ := next_power (a := 32000000) (by decide) (max 64000000 K)
    (le_max_left _ _)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k,hk,hlo,hhi⟩ := hN n hn
  exact ⟨⟨_, k, hlo, hhi, rfl, le_trans (by decide)
    ((le_max_left _ _).trans hk.le)⟩, (le_max_right _ _).trans hk.le⟩

end
end SFM.FiniteMenu.Padding
