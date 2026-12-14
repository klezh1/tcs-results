module

public import Precision.Sign

/-! Weak duality and strictness for a finite ordinary covering LP. -/

@[expose] public section
namespace Precision
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def BooleanMatrix (A : I → J → ℚ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

def Covers (A : I → J → ℚ) (x : J → ℚ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, 1 ≤ ∑ j, A i j * x j

def ZeroOne (x : J → ℚ) : Prop := ∀ j, x j = 0 ∨ x j = 1

def TightDual (A : I → J → ℚ) (y : I → ℚ) : Prop :=
  (∀ i, 0 < y i) ∧ ∀ j, ∑ i, A i j * y i = 1

theorem tight_dual_sum {A : I → J → ℚ} {y : I → ℚ} (hy : TightDual A y)
    (x : J → ℚ) :
    (∑ i, (∑ j, A i j * x j) * y i) = ∑ j, x j := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (∑ i, A i j * y i) * x j := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = x j := by rw [hy.2 j, one_mul]

theorem weak_duality {A : I → J → ℚ} {x : J → ℚ} {y : I → ℚ}
    (hx : Covers A x) (hy : TightDual A y) : ∑ i, y i ≤ ∑ j, x j := by
  rw [← tight_dual_sum hy x]
  apply sum_le_sum
  intro i _
  exact le_mul_of_one_le_left (hy.1 i).le (hx.2 i)

theorem all_tight {A : I → J → ℚ} {x : J → ℚ} {y : I → ℚ}
    (hx : Covers A x) (hy : TightDual A y) (h : (∑ j, x j) ≤ ∑ i, y i) :
    ∀ i, ∑ j, A i j * x j = 1 := by
  have le : ∀ i ∈ univ, y i ≤ (∑ j, A i j * x j) * y i :=
    fun i _ => le_mul_of_one_le_left (hy.1 i).le (hx.2 i)
  have heq := (sum_eq_sum_iff_of_le le).mp
    (by rw [tight_dual_sum hy x]; exact le_antisymm (weak_duality hx hy) h)
  intro i
  apply mul_right_cancel₀ (hy.1 i).ne'
  rw [one_mul]
  exact (heq i (mem_univ i)).symm

theorem zero_one_card {x : J → ℚ} (h : ZeroOne x) :
    (∑ j, x j) = ((univ.filter fun j => x j = 1).card : ℚ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro j _
  rcases h j with hj | hj <;> simp [hj]

theorem integer_cost_at_least_two {x : J → ℚ} (h : ZeroOne x)
    (hc : 1 < ∑ j, x j) : 2 ≤ ∑ j, x j := by
  rw [zero_one_card h] at hc ⊢
  have hn : 1 < (univ.filter fun j => x j = 1).card := by exact_mod_cast hc
  exact_mod_cast (show 2 ≤ (univ.filter fun j => x j = 1).card from hn)

end
end Precision
