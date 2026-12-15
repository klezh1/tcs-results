module

public import SFM.RepairPlateaus
public import SFM.RepairPeaksBill

/-!
# Paying the calibration from geometric counts

Each of the two charges, the physical bank and the repeated trial,
takes at most one eighth of its respective station allowance. When
the model is unchanged, even the trial needs only a fraction of a
single installed coordinate's credit.
-/

@[expose] public section
namespace SFM.Repair.Limits

open Finset InformationCost Budget RestrictionAudit
open CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {s : Scale} {n m Q T u j r : ℕ}

private theorem eighth (h : Large s n) :
    2 * (overhead n : ℝ)^258 ≤ 1/8 * s.p 1 := by
  have hm : (16:ℝ) ≤ overhead n := by exact_mod_cast (Limits.parameters n).2.1
  have ht := mul_le_mul_of_nonneg_right hm (pow_nonneg (Nat.cast_nonneg (overhead n)) 258)
  rw [← pow_succ'] at ht
  have hh := ht.trans (h.cost _ (by decide))
  linarith only [hh]

theorem credit_sites (h : Large s n)
    (hq : (Q : ℝ) ≤ 863 * s.p 31999680)
    (ht : (T : ℝ) ≤ (overhead n:ℝ)^2 * s.p 31999936) :
    (((2*Q+T+1) * overhead n ^ 256 : ℕ):ℝ) ≤ 1/8 * s.p 1 * s.p 31999936 := by
  have ho : (2048:ℝ) ≤ overhead n := by
    exact_mod_cast (show 2048 ≤ 2^20 by decide).trans (overhead_min n)
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2048) ho 2
  have hh := mul_le_mul_of_nonneg_right he (s.nn 31999936)
  have hs := step_of_small s 31999680 (by decide)
  have hi := s.mono (show (31999680:ℤ) ≤ 31999936 by decide)
  have h₁ : 2 * (Q:ℝ) + T + 1 ≤ 2 * (overhead n:ℝ)^2 * s.p 31999936 := by
    linarith only [hq,ht,hh,hs,hi]
  push_cast
  refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (eighth h) (s.nn _))
  exact le_of_eq (by ring)

theorem credit_phase (h : Large s n)
    (hu : (u:ℝ) ≤ s.p 2944000) (hj : j ≤ jumpCap s) (hr : r+1 ≤ overhead n) :
    (((r+1) * ((u*(j+1)+1) * overhead n ^ 256) : ℕ) : ℝ) ≤
       1/8 * s.p 1 * s.p 24277718 := by
  have hj' := jump_price s (show 8194 ≤ overhead n from
    (show 8194 ≤ 2^20 by decide).trans (overhead_min n))
  have hd : (j:ℝ)+1 ≤ (overhead n:ℝ) * s.p 640384 :=
    (add_le_add_left (Nat.cast_le.mpr hj) _).trans hj'
  have hm := mul_le_mul hu hd (by positivity) (s.nn _)
  rw [mul_left_comm,s.mul] at hm
  have hx := hm.trans (mul_le_mul_of_nonneg_left (s.mono
    (show (2944000+640384 : ℤ) ≤ 24277718 by decide)) (Nat.cast_nonneg _))
  have he := one_le_mul_of_one_le_of_one_le (overhead_real n)
    (step_of_small s 24277718 (by decide))
  have hh : (u:ℝ)*(j+1)+1 ≤ 2*(overhead n:ℝ)*s.p 24277718 := by linarith only [hx,he]
  have h₁ : (r:ℝ)+1 ≤ overhead n := by exact_mod_cast hr
  push_cast
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right hh
    (pow_nonneg (Nat.cast_nonneg _) _)) (by positivity) (Nat.cast_nonneg _)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (eighth h) (s.nn _))
  exact le_of_eq (by ring)

theorem credit_quiet (h : Large s n) (hr : r+1 ≤ overhead n) :
    (((r+1) * overhead n ^ 256 : ℕ) : ℝ) ≤ 1/8 * s.p 1 := by
  rw [Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)).trans ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ (overhead_real n) (show 256+1 ≤ 258 by decide)).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans (eighth h))

theorem transitions (h : Large s n) (hm : m ≤ n) :
    (Projection.exceptionCap s m : ℝ) ≤ (overhead n:ℝ)^2 * s.p 31999936 := by
  have hi : Fintype.card (Index m) ≤ n+2 := by
    simp only [Index,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]; omega
  have hz := h.levels_scaled hi
  have hf : (2:ℝ) * BaseField.bins (Fintype.card (Index m)) ≤ overhead n := by
    exact_mod_cast (show 2 * BaseField.bins (Fintype.card (Index m)) ≤ overhead n by
      unfold BaseField.bins; omega)
  have hh : (Fintype.card (Index m):ℝ) ≤ 2*(n:ℝ) := by
    exact_mod_cast (show Fintype.card (Index m) ≤ 2*n by have := h.hn; omega)
  unfold Projection.exceptionCap
  refine (Nat.floor_le (div_nonneg (by positivity) (s.nn _))).trans ?_
  rw [div_le_iff₀ (s.positive _),mul_assoc _ (s.p 31999936),s.mul,
    show (31999936:ℤ) + 64 = 32000000 by decide,s.unit,h.actual]
  refine (mul_le_mul hf hh (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm (overhead n:ℝ),sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ overhead n by exact_mod_cast
      (show 2 ≤ 2^20 by decide).trans (overhead_min n)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end
end SFM.Repair.Limits
