module

public import SFM.FiniteMenuInstall
public import SFM.InternalPriceLength

/-!
# Counts for installing a family of comparison ledgers

Each nonempty window pays once per occupied position per level and
pair of keys. The terminal comparisons are paid only once per window.
Only an aggregate occupied-position bound is needed across windows.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset FiniteMenu BaseField
open scoped Classical
noncomputable section

variable (s : Budget.Scale)

def work (k d g : ℕ) := (d + 1) * k * (1 + g ^ 2) + 2 * g + g ^ 2

theorem per_window {k d g : ℕ} (hk : 1 ≤ k)
    (hd : (d:ℝ) + 1 ≤ s.p 1) (hg : (g:ℝ) ≤ s.p 67) :
    (work k d g : ℝ) ≤ s.p 136 * k := by
  have hg₂ : (g:ℝ)^2 ≤ s.p 134 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hg 2).trans ?_
    rw [sq,s.mul]
    exact le_rfl
  have h₁ : 1 + (g:ℝ)^2 ≤ 2 * s.p 134 := by
    linarith only [hg₂,FilterTail.scale_ge s (a := 134) (by decide)]
  have h₂ : ((d:ℝ) + 1) * (1 + (g:ℝ)^2) ≤ 2 * s.p 135 := by
    refine (mul_le_mul hd h₁ (by positivity) (s.nn _)).trans ?_
    rw [mul_left_comm, s.mul]
    exact le_rfl
  have h₃ : s.p 135 ≤ s.p 135 * k :=
    le_mul_of_one_le_right (s.nn _) (by exact_mod_cast hk)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) k)
  have h₅ := mul_le_mul_of_nonneg_right (s.step_le (show (135:ℤ) < 136 by decide))
    (Nat.cast_nonneg (α := ℝ) k)
  unfold work
  push_cast
  linarith only [h₃,h₄,h₅,hg,hg₂,s.mono (show (67:ℤ) ≤ 135 by decide),
    s.mono (show (134:ℤ) ≤ 135 by decide), s.nn 135]

variable {s} {n : ℕ} {α ι W : Type} [Fintype W]

structure Family (s : Budget.Scale) (n : ℕ) (a : W → List (Instruction α ι)) where
  positions : W → ℕ
  depth : W → ℕ
  keys : W → ℕ
  empty : ∀ w, positions w = 0 → a w = []
  total : (∑ w, (positions w : ℝ)) ≤ s.p 31999681
  levels : ∀ w, (depth w:ℝ) + 1 ≤ s.p 1
  width : ∀ w, (keys w:ℝ) ≤ s.p 67
  length : ∀ w, (a w).length ≤ work (positions w) (depth w) (keys w)
  passes : ∀ w, ∀ I ∈ a w, (I.passes : ℝ) ≤ s.p 1
  ground : ∀ w, ∀ I ∈ a w, Fintype.card I.X ≤ n
  capped : ∀ w, ∀ I ∈ a w, I.Capped n

namespace Family
variable {a : W → List (Instruction α ι)} (H : Family s n a)
include H

theorem count : (∑ w, ((a w).length : ℝ)) ≤ s.p 31999817 := by
  calc
    _ ≤ ∑ w, s.p 136 * H.positions w := by
      refine sum_le_sum fun w _ => ?_
      rcases Nat.eq_zero_or_pos (H.positions w) with hx|hx
      · simp only [H.empty w hx, List.length_nil, hx, Nat.cast_zero,mul_zero,le_refl]
      exact (Nat.cast_le.mpr (H.length w)).trans
        (per_window s hx (H.levels w) (H.width w))
    _ ≤ s.p 136 * s.p 31999681 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left H.total (s.nn _)
    _ = _ := s.mul _ _

end Family
end
end SFM.InternalPrice.Install
