module

public import SFM.InternalPriceInstallFits
public import SFM.BaseFieldScene

/-!
# Deriving the family bounds from the geometry

A single polylogarithmic reserve covers the depth of each pilot,
the sorting depth, the number of signed coordinates and the repetition
count. The window length bound supplied by the actual merge construction
is applied with the occupied, rather than ambient, number of positions.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset FiniteMenu FiniteMenu.Parameters BaseField BaseField.Slots
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n P : ℕ} {α ι W : Type} [Fintype W]

structure Reserve (s : Budget.Scale) (n P : ℕ) : Prop where
  size : s.n = n
  levels : 4 * Sparse.levels n ≤ P
  polylog : 64 * (P:ℝ)^4 ≤ s.p 1

namespace Reserve
variable (R : Reserve s n P)
include R

theorem one : 1 ≤ (P:ℝ) := by
  have h := R.levels
  exact_mod_cast (show 1 ≤ P by have := Sparse.levels_pos n; omega)

theorem tiny : (P:ℝ) ≤ s.p 1 := by
  have h := le_self_pow₀ R.one (by decide : (4:ℕ) ≠ 0)
  linarith only [h,R.one,R.polylog]

theorem depth {k : ℕ} (hk : k ≤ n) : (Nat.clog 2 k : ℝ) + 1 ≤ s.p 1 := by
  have hl : Nat.clog 2 k + 1 ≤ P := by
    have := R.levels
    have := Nat.clog_mono_right 2 hk
    unfold Sparse.levels at *
    omega
  exact le_trans (by exact_mod_cast hl : (Nat.clog 2 k : ℝ) + 1 ≤ (P:ℝ)) R.tiny

theorem repetitions : (repeats n : ℝ) + 1 ≤ s.p 10 := by
  have hl : layers n ≤ Nat.clog 2 n + 1 :=
    Nat.clog_le_of_le_pow (by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
  have hu : (layers n : ℝ) ≤ s.p 1 :=
    le_trans (by exact_mod_cast hl : (layers n:ℝ) ≤ (Nat.clog 2 n:ℝ)+1) (R.depth le_rfl)
  rw [repeats,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hu,R.one,R.tiny,s.step_le (show (1:ℤ) < 2 by decide),
    s.step_le (show (2:ℤ) < 10 by decide)]

theorem passes {d : ℕ} (hd : d ≤ P) :
    (PriceTransport.passes n d : ℝ) ≤ s.p 1 := by
  have h : 4 * (Sparse.levels n : ℝ) ≤ (P:ℝ) := by exact_mod_cast R.levels
  have he := mul_le_mul (Nat.cast_le.mpr hd)
    (pow_le_pow_left₀ (by positivity) h 3) (by positivity) (by positivity)
  rw [PriceTransport.passes,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [he,R.polylog]

theorem total {k : W → ℕ} (hk : (∑ w, (k w : ℝ)) ≤ P * s.p 31999680) :
    (∑ w, (k w : ℝ)) ≤ s.p 31999681 :=
  hk.trans ((mul_le_mul_of_nonneg_right R.tiny (s.nn _)).trans_eq (s.mul _ _))

variable {B Z : Type} [Fintype B] [DecidableEq B] [Fintype Z] [Nonempty Z]
  [DecidableEq α] (T : Scene α ι B Z)

theorem keys (hz : Fintype.card Z ≤ P) (hu : T.h/T.u ≤ s.p 65) :
    (T.keys.length : ℝ) ≤ s.p 67 := by
  have hm : mult Z ≤ s.p 1 := (Nat.cast_le.mpr hz).trans R.tiny
  have ha := mul_le_mul hm hu
    (div_nonneg (T.tracks.positive.le.trans T.pitch) T.tracks.positive.le) (s.nn _)
  rw [s.mul] at ha
  refine T.key_count.trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 28)).trans
    ((mul_le_mul_of_nonneg_right (by norm_num : (28:ℝ) ≤ 32) (s.nn _)).trans
      (s.step_le (by decide)))

end Reserve
end
end SFM.InternalPrice.Install
