module

public import JRP.Common
public import Mathlib.Data.Fintype.BigOperators

/-!
The only input from the anti-Hadamard construction is a finite sign
matrix with an entrywise nonnegative inverse.  All calculations below
are over the rationals.
-/

@[expose] public section
namespace Precision
open Finset
open scoped Classical
noncomputable section

structure Signs (ι : Type) [Fintype ι] where
  B : ι → ι → ℚ
  C : ι → ι → ℚ
  signs : ∀ i j, B i j = 1 ∨ B i j = -1
  nn : ∀ i j, 0 ≤ C i j
  leftInv : ∀ j k, ∑ i, C j i * B i k = if j = k then 1 else 0
  rightInv : ∀ i k, ∑ j, B i j * C j k = if i = k then 1 else 0

namespace Signs
variable {ι : Type} [Fintype ι] (a : Signs ι)

def u (j : ι) : ℚ := ∑ i, a.C j i
def v (i : ι) : ℚ := ∑ j, a.C j i
def σ : ℚ := ∑ j, a.u j

theorem sum_v : ∑ i, a.v i = a.σ := by
  unfold v σ u
  rw [sum_comm]

theorem u_pos (j : ι) : 0 < a.u j := by
  apply sum_pos' (fun i _ => a.nn j i)
  by_contra! h
  have hz (i : ι) : a.C j i = 0 := le_antisymm (h i (mem_univ i)) (a.nn _ _)
  have hin := a.leftInv j j
  simp [hz] at hin

theorem v_pos (i : ι) : 0 < a.v i := by
  apply sum_pos' (fun j _ => a.nn j i)
  by_contra! h
  have hz (j : ι) : a.C j i = 0 := le_antisymm (h j (mem_univ j)) (a.nn _ _)
  have hin := a.rightInv i i
  simp [hz] at hin

theorem σ_pos [Nonempty ι] : 0 < a.σ :=
  sum_pos (fun j _ => a.u_pos j) univ_nonempty

theorem u_le (j : ι) : a.u j ≤ a.σ :=
  single_le_sum (fun i _ => (a.u_pos i).le) (mem_univ j)

theorem Bu (i : ι) : ∑ j, a.B i j * a.u j = 1 := by
  simp only [u, mul_sum]
  rw [sum_comm]
  simp only [a.rightInv]
  simp

theorem vB (j : ι) : ∑ i, a.v i * a.B i j = 1 := by
  simp only [v, sum_mul]
  rw [sum_comm]
  simp only [a.leftInv]
  simp

theorem left_action (z : ι → ℚ) (j : ι) :
    ∑ i, a.C j i * (∑ k, a.B i k * z k) = z j := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, a.leftInv]
  simp

theorem unique_solution (z : ι → ℚ) (c : ℚ)
    (h : ∀ i, ∑ k, a.B i k * z k = c) (j : ι) :
    z j = a.u j * c := by
  rw [← a.left_action z j]
  simp only [h, ← sum_mul, u]

def G (i j : ι) : ℚ := (1 + a.B i j) / 2

theorem bool_G (i j : ι) : a.G i j = 0 ∨ a.G i j = 1 := by
  unfold G
  rcases a.signs i j with h | h
  · right
    rw [h]
    norm_num
  · left
    rw [h]
    norm_num

theorem twice_G (z : ι → ℚ) (i : ι) :
    2 * (∑ j, a.G i j * z j) = (∑ j, z j) + ∑ j, a.B i j * z j := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold G; ring

theorem twice_GT (z : ι → ℚ) (j : ι) :
    2 * (∑ i, a.G i j * z i) = (∑ i, z i) + ∑ i, z i * a.B i j := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold G; ring

theorem Gu (i : ι) :
    2 * (∑ j, a.G i j * a.u j) = a.σ + 1 := by
  rw [a.twice_G, a.Bu]
  rfl

theorem GTv (j : ι) :
    2 * (∑ i, a.G i j * a.v i) = a.σ + 1 := by
  rw [a.twice_GT, a.vB, a.sum_v]

def δ : ℚ := 1 / (a.σ + 1)

variable [Nonempty ι]

theorem δ_pos : 0 < a.δ := by
  have hp := a.σ_pos
  unfold δ
  positivity

theorem δ_identity : (a.σ + 1) * a.δ = 1 := by
  have h : a.σ + 1 ≠ 0 := ne_of_gt (add_pos a.σ_pos one_pos)
  unfold δ
  field_simp

theorem δ_lt : a.δ < 1 := by
  have h := mul_pos a.σ_pos a.δ_pos
  linarith [a.δ_identity]

theorem δ_le {K : ℚ} (hK : 0 < K) (h : K ≤ a.σ) :
    a.δ < 1 / K := by
  rw [lt_div_iff₀ hK]
  have h' := mul_le_mul_of_nonneg_left h a.δ_pos.le
  linarith [a.δ_identity, a.δ_pos]

end Signs
end
end Precision
