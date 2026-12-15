module

public import SFM.RepairModelReserve
public import SFM.RepairVisit

/-!
# Combining the price and field budgets

The reset bill also covers a separate charge for both live boundary
bins even when no birth label moved. Doubling the subpower overhead
handles that charge and the price record work on the same exponents.
-/

@[expose] public section
namespace SFM.Repair

open Finset Budget
open scoped Classical
noncomputable section

variable {s : Scale} {Q T P A L : ℕ} {u : Reset}

def Reset.padded (u : Reset) := { u with moved := max 1 u.moved, jump := max 1 u.jump }

theorem Fits.padded (hf : Fits s P u) (hp : 1 ≤ P) :
    Fits s (2*P) u.padded := by
  have hP : (P : ℝ) ≤ ((2*P : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have h (i : ℤ) := mul_le_mul_of_nonneg_right hP (s.nn i)
  refine ⟨?_,hf.marks,?_,hf.primary.trans (h _),hf.sparse.trans (h _),
    hf.large.trans (h _),hf.factor.trans (h _)⟩
  · rw [Reset.padded,Nat.cast_max,Nat.cast_one]
    exact max_le (step_of_small _ _ (by decide)) hf.moved
  · by_cases he : 1 ≤ u.jump
    · simp only [Reset.padded,max_eq_right he]
      exact hf.jump.trans (h _)
    · simp only [Reset.padded,max_eq_left (le_of_not_ge he)]
      have h₁ : 1 ≤ (P : ℝ) := by exact_mod_cast hp
      have h₂ := one_le_mul_of_one_le_of_one_le h₁ (step_of_small s 640384 (by decide))
      push_cast
      linarith only [h₂]

theorem more_reset (u : Reset) (P : ℕ) :
    u.bill P + (u.moved * (u.jump+1)+1) * P ≤ u.padded.bill (2*P) := by
  have h₁ : u.moved ≤ u.padded.moved := le_max_right _ _
  have h₂ : u.jump ≤ u.padded.jump := le_max_right _ _
  have h₃ : 1 ≤ u.padded.moved := le_max_left _ _
  have h₄ : 1 ≤ u.padded.jump := le_max_left _ _
  have h₅ : P ≤ u.padded.moved*u.padded.jump*P := Nat.le_mul_of_pos_left _
    (Nat.mul_pos h₃ h₄)
  have h₆ : u.bill P ≤ u.padded.bill P := by
    unfold Reset.bill
    gcongr <;> exact le_rfl
  have h₇ : (u.moved * (u.jump+1)+1) * P ≤
      (u.padded.moved * (u.padded.jump+1)+1) * P := by gcongr
  refine (Nat.add_le_add h₆ h₇).trans ?_
  unfold Reset.bill
  ring_nf at h₅ ⊢
  omega

theorem joint_reset (hp : 1 ≤ P) (ho : 64 * (((2*P : ℕ) : ℝ))^4 ≤ s.p 1)
    (hf : Fits s P u) {x y : ℕ} (hx : x ≤ u.bill P)
    (hy : y ≤ (u.moved * (u.jump + 1)+1)*P) :
    ((x+y : ℕ) : ℝ) ≤ s.p 1 * s.p 24277718 :=
  (Nat.cast_le.mpr ((Nat.add_le_add hx hy).trans (more_reset u P))).trans
    (reset_price (by omega : 1 ≤ 2*P) ho (hf.padded hp))

theorem first_aux (hp : 1 ≤ P) (hf : BirthFits s Q T A L P) :
    (((2*Q+T+1)*P : ℕ) : ℝ) ≤ 4 * (P : ℝ)^4 * s.p 31999936 := by
  have h₁ : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  have h₂ := one_le_mul_of_one_le_of_one_le h₁ (step_of_small s 31999936 (by decide))
  have h₃ := hf.sites.trans (mul_le_mul_of_nonneg_left
    (s.mono (show (31999680 : ℤ) ≤ 31999936 by decide)) (Nat.cast_nonneg _))
  have h₄ : (2:ℝ)*Q+T+1 ≤ 4 * P * s.p 31999936 := by
    linarith only [h₂,h₃,hf.transitions]
  push_cast
  refine (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg P)).trans ?_
  rw [mul_right_comm, mul_assoc 4, ← sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) zero_le_four) (s.nn _)

theorem joint_initial (hp : 1 ≤ P) (ho : 64 * (P:ℝ)^4 ≤ s.p 1)
    (hf : BirthFits s Q T A L P) {x y : ℕ} (hx : x ≤ Program.initialBill Q T A L P)
    (hy : y ≤ (2*Q+T+1)*P) {z : ℝ} (hz : z ≤ 12 * (P:ℝ)^4 * s.p 31999936) :
    ((x+y : ℕ) : ℝ) + z ≤ s.p 1 * s.p 31999936 := by
  rw [Nat.cast_add,add_assoc]
  refine (add_le_add_left (Nat.cast_le.mpr hx) _).trans (initial_price hp ho hf ?_)
  have hh := (Nat.cast_le.mpr hy).trans (first_aux hp hf)
  linarith only [hh,hz]

end
end SFM.Repair
