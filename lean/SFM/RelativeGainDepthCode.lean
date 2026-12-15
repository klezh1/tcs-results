module

public import SFM.RelativeGainAllSizes
public import Mathlib.Data.Nat.Find

/-!
# Integer evaluation of the dimension-dependent query cap

For a nonnegative rational exponent between zero and two, an integer
comparison suffices to decide each candidate query bound. The search
over the bounds requires no real arithmetic.
-/

@[expose] public section
namespace SFM.ValueTree.Affine.Search

def integerCap (C n a b : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k^b ≤ C^b * n^a) (C * (n+1)^2)

theorem rational_pow (C n a b : ℕ) {r : ℝ} (he : r * (b:ℝ) = a) :
    ((C:ℝ) * (n:ℝ)^r)^b = ((C^b * n^a:ℕ):ℝ) := by
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),he,Real.rpow_natCast,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]

theorem integerCap_eq (C n a b : ℕ) {r : ℝ} (he : r * (b:ℝ) = a)
    (hb : b ≠ 0) (hr : 0 ≤ r) (hr' : r ≤ 2) :
    integerCap C n a b = ⌊(C:ℝ) * (n:ℝ)^r⌋₊ := by
  let x := (C:ℝ) * (n:ℝ)^r
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have htest (k : ℕ) : (k:ℝ) ≤ x ↔ k^b ≤ C^b * n^a := by
    rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hx hb,rational_pow C n a b he,← Nat.cast_pow]
    exact Nat.cast_le
  have hu : ⌊x⌋₊ ≤ C * (n+1)^2 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine (Nat.floor_le hx).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Real.rpow_le_rpow (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one) hr).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr'
  have hfloor := (htest _).mp (Nat.floor_le hx)
  let P (k : ℕ) := k^b ≤ C^b * n^a
  exact le_antisymm (Nat.le_floor ((htest _).mpr (Nat.findGreatest_spec (P := P) hu hfloor)))
    (Nat.le_findGreatest (P := P) hu hfloor)

theorem scaled_pow (C n : ℕ) :
    ((C:ℝ) * (n:ℝ)^((2:ℝ)-1/1000000))^(1000000:ℕ) =
      ((C^1000000 * n^1999999:ℕ):ℝ) :=
  rational_pow C n _ _ (by norm_num)

def cap (C n : ℕ) : ℕ := integerCap C n 1999999 1000000

theorem cap_eq (C n : ℕ) :
    cap C n = ⌊(C:ℝ) * (n:ℝ)^((2:ℝ)-1/1000000)⌋₊ :=
  integerCap_eq C n _ _ (by norm_num) (by decide) (by norm_num) (by norm_num)

end SFM.ValueTree.Affine.Search
