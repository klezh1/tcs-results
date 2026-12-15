module

public import SFM.PriceTransportThreshold
public import SFM.InformationCostLargeInteger

/-!
# Calibration and bias budgets at the padded size

The older installation and every trial get separate error terms.
The older term is outside the multiplier for repeated trials.
-/

@[expose] public section
namespace SFM.PriceTransport.Threshold
open InformationCost Repair
noncomputable section

variable {s : Budget.Scale} {n d B a b : ℕ} (h : Large s n)

theorem rounds_count (n : ℕ) : rounds n + 1 ≤ overhead n := by
  have := positive n
  change 305 * levels n + 1 ≤ 2^20 * levels n
  omega

include h

theorem rounds_le : (rounds n : ℝ) + 1 ≤ n :=
  (show (rounds n : ℝ) + 1 ≤ (overhead n:ℝ) by exact_mod_cast rounds_count n).trans
    (h.unit_cost.trans ((s.mono (by decide : (1:ℤ) ≤ 32000000)).trans_eq
      (s.unit.trans h.actual)))

private theorem base : 32 ≤ (n:ℝ) := by exact_mod_cast h.hn

theorem mesh_code (hd : Dyadic.Good s d) : d ≤ depth n := by
  have hs := Nat.clog_mono_right 2 (h.dyadic hd)
  rw [Nat.clog_pow _ _ (by decide)] at hs
  exact hs

omit h in
private theorem power (x : ℝ) (hx : 0 ≤ x) :
    x^(-(300:ℝ)) = 1 / x^300 := by
  rw [Real.rpow_neg hx,one_div]
  congr 1
  convert Real.rpow_natCast x 300 using 1

theorem precision : ((2*n:ℕ):ℝ)^(-(300:ℝ)) ≤ 1 / (n:ℝ)^300 := by
  rw [power _ (Nat.cast_nonneg _)]
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by norm_num) (base h)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn.le
    (Nat.cast_le.mpr (by omega)) _)

theorem bias (hd : Dyadic.Good s d) (hb : 0 < B) :
    ((2*n:ℕ):ℝ)^(-(300:ℝ)) ≤ s.p (-640000000) * (B * Mesh.scale d) := by
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by norm_num) (base h)
  have ho : 1 ≤ (n:ℝ) := le_trans (by norm_num) (base h)
  have hp : s.p (-640000000) = 1 / (n:ℝ)^20 := by
    rw [Budget.Scale.p,h.actual,show ((-640000000:ℤ):ℝ)/32000000 = -(↑(20:ℕ):ℝ) by norm_num,
      Real.rpow_neg hn.le,Real.rpow_natCast,one_div]
  have hw : 1 / (n:ℝ)^2 ≤ Mesh.scale d := by
    refine (one_div_le_one_div_of_le (by positivity : (0:ℝ) < ((2^d : ℕ) : ℝ))
      (show ((2^d:ℕ):ℝ) ≤ (n:ℝ)^2 by exact_mod_cast h.dyadic hd)).trans ?_
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [hp]
  calc
    _ ≤ 1 / (n:ℝ)^300 := precision h
    _ ≤ 1 / (n:ℝ)^(20+2) := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ ho (by decide))
    _ = 1 / (n:ℝ)^20 * (1 / (n:ℝ)^2) := by rw [pow_add,one_div,one_div,one_div,mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hw.trans (le_mul_of_one_le_left (Mesh.scale_pos _).le (Nat.one_le_cast.mpr hb)))
      (by positivity)

theorem tail : (1/2:ℝ)^(rounds n+1) ≤ 1 / (n:ℝ)^300 := by
  rw [one_div,inv_pow,← one_div]
  have ho : 1 ≤ (n:ℝ) := le_trans (by norm_num) (base h)
  have hh : (n:ℝ) ≤ 2^levels n := by
    exact_mod_cast (show n ≤ 2*n by omega).trans (long n).le
  refine one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le ho) _) ?_
  refine (pow_le_pow_left₀ (Nat.cast_nonneg n) hh _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by unfold rounds; omega)

theorem aggregate (ha : a ≤ n^40) (hb : b ≤ n^40) :
    ((rounds n:ℝ)+1)*(a*((2*n:ℕ):ℝ)^(-(300:ℝ))) +
        (1/2:ℝ)^(rounds n+1) + b*((2*n:ℕ):ℝ)^(-(300:ℝ)) ≤
      1/(4*(n:ℝ)^200) := by
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by norm_num) (base h)
  have ho : 1 ≤ (n:ℝ) := le_trans (by norm_num) (base h)
  have hx : (rounds n : ℝ)+1 ≤ (n:ℝ)^40 :=
    (rounds_le h).trans (le_self_pow₀ ho (by decide))
  have ha' : (a:ℝ) ≤ (n:ℝ)^40 := by exact_mod_cast ha
  have hb' : (b:ℝ) ≤ (n:ℝ)^40 := by exact_mod_cast hb
  have h80 : 1 ≤ (n:ℝ)^80 := one_le_pow₀ ho
  have h40 : (n:ℝ)^40 ≤ (n:ℝ)^80 := pow_le_pow_right₀ ho (by decide)
  have hx' : ((rounds n:ℝ)+1)*a ≤ (n:ℝ)^80 :=
    (mul_le_mul hx ha' (Nat.cast_nonneg _) (by positivity)).trans_eq (pow_add _ 40 40).symm
  have hm := mul_le_mul_of_nonneg_right h80 (by positivity : 0 ≤ 1/(n:ℝ)^300)
  rw [one_mul] at hm
  rw [← mul_assoc]
  refine (add_le_add (add_le_add (mul_le_mul hx' (precision h) (by positivity)
    (by positivity)) ((tail h).trans hm)) (mul_le_mul (hb'.trans h40) (precision h)
    (by positivity) (by positivity))).trans ?_
  rw [← add_mul,← add_mul,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : 12 ≤ (n:ℝ)^20 :=
    (show (12:ℝ) ≤ 32 by norm_num).trans ((base h).trans (le_self_pow₀ ho (by decide)))
  calc
    _ = 12 * (n:ℝ)^280 := by ring
    _ ≤ (n:ℝ)^20 * (n:ℝ)^280 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← pow_add,one_mul]

theorem small (ha : a ≤ n^40) : (a:ℝ)*((2*n:ℕ):ℝ)^(-(300:ℝ)) ≤ 1/4 := by
  have hh := aggregate h (a := 0) (Nat.zero_le _) ha
  rw [Nat.cast_zero,zero_mul,mul_zero,zero_add] at hh
  refine (le_add_of_nonneg_left (by positivity)).trans (hh.trans ?_)
  refine one_div_le_one_div_of_le (by norm_num) ?_
  exact le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 32).trans (base h)))

end
end SFM.PriceTransport.Threshold
