module

public import Precision.Covering

/-! A concrete Boolean incidence matrix, its optimal LP vertex,
a positive optimal dual, and an integer optimum. -/

@[expose] public section
namespace Precision
open Finset
open scoped Classical
noncomputable section
namespace Signs
abbrev Row (ι : Type) := Option (Bool × ι)
abbrev Col (ι : Type) := Bool ⊕ ι

variable {ι : Type} [Fintype ι] (a : Signs ι)

def A : Row ι → Col ι → ℚ
  | none, .inl _ => 1
  | none, .inr _ => 0
  | some (b, _), .inl c => if b = c then 1 else 0
  | some (_, i), .inr j => a.G i j

def primal : Col ι → ℚ
  | .inl _ => 1/2
  | .inr j => a.u j * a.δ

def dual : Row ι → ℚ
  | none => a.δ
  | some (_, i) => a.v i * a.δ

def pairCover : Col ι → ℚ
  | .inl _ => 1
  | .inr _ => 0

theorem boolean : BooleanMatrix a.A := by
  rintro (_|⟨b,i⟩) (c|j)
  · exact Or.inr rfl
  · exact Or.inl rfl
  · by_cases h : b = c <;> simp [A, h]
  · exact a.bool_G i j

theorem matdims : Fintype.card (Row ι) = 2 * Fintype.card ι + 1 ∧
    Fintype.card (Col ι) = Fintype.card ι + 2 := by
  simp [Row, Col, Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Nat.add_comm]

theorem first (x : Col ι → ℚ) :
    (∑ j, a.A none j * x j) = x (.inl true) + x (.inl false) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp [A]

theorem next (x : Col ι → ℚ) (b : Bool) (i : ι) :
    (∑ j, a.A (some (b,i)) j * x j) =
    x (.inl b) + ∑ j, a.G i j * x (.inr j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  cases b <;> simp [A]

theorem primal_sum_eq :
    (∑ j, a.primal j) = 1 + a.σ * a.δ := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [primal, ← sum_mul, σ]
  ring

theorem dual_sum_eq :
    (∑ i, a.dual i) = a.δ + 2 * (a.σ * a.δ) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [dual, ← sum_mul, a.sum_v]
  ring

theorem pair_is_cover : Covers a.A pairCover ∧ ZeroOne (pairCover (ι := ι)) ∧
    ∑ j : Col ι, pairCover j = 2 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (c|j) <;> simp [pairCover]
  · rintro (_|⟨b,i⟩)
    · rw [a.first]
      norm_num [pairCover]
    · rw [a.next]
      simp [pairCover]
  · rintro (c|j) <;> simp [pairCover]
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    norm_num [pairCover]

variable [Nonempty ι]

theorem primal_open : ∀ j, 0 < a.primal j ∧ a.primal j < 1 := by
  rintro (c|j)
  · norm_num [primal]
  · change 0 < a.u j * a.δ ∧ a.u j * a.δ < 1
    refine ⟨mul_pos (a.u_pos j) a.δ_pos, ?_⟩
    have h := mul_lt_mul_of_pos_right (show a.u j < a.σ+1 by linarith [a.u_le j]) a.δ_pos
    rw [a.δ_identity] at h
    exact h

theorem primal_tight : ∀ i, ∑ j, a.A i j * a.primal j = 1 := by
  rintro (_|⟨b,i⟩)
  · rw [a.first]
    norm_num [primal]
  · rw [a.next]
    simp only [primal, ← mul_assoc, ← sum_mul]
    linarith [congrArg (fun t => t * a.δ) (a.Gu i), a.δ_identity]

theorem dual_tight : TightDual a.A a.dual := by
  constructor
  · rintro (_|⟨b,i⟩)
    · exact a.δ_pos
    · exact mul_pos (a.v_pos i) a.δ_pos
  · rintro (b|j)
    · rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
      cases b <;> simp [A, dual, ← sum_mul, a.sum_v] <;> linarith [a.δ_identity]
    · rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [A, dual, zero_mul, zero_add, ← mul_assoc, ← sum_mul]
      linarith [congrArg (fun t => t * a.δ) (a.GTv j), a.δ_identity]

theorem primal_cost : (∑ j, a.primal j) = 2 - a.δ := by
  rw [a.primal_sum_eq]
  linarith [a.δ_identity]

theorem dual_cost : (∑ i, a.dual i) = 2 - a.δ := by
  rw [a.dual_sum_eq]
  linarith [a.δ_identity]

theorem primal_covers : Covers a.A a.primal :=
  ⟨fun j => (a.primal_open j).1.le, fun i => (a.primal_tight i).ge⟩

theorem lp_bound {x : Col ι → ℚ} (hx : Covers a.A x) :
    2 - a.δ ≤ ∑ j, x j := by
  rw [← a.dual_cost]
  exact weak_duality hx a.dual_tight

theorem integer_bound {x : Col ι → ℚ} (hx : Covers a.A x) (hi : ZeroOne x) :
    2 ≤ ∑ j, x j := by
  apply integer_cost_at_least_two hi
  linarith [a.lp_bound hx, a.δ_lt]

theorem unique {x : Col ι → ℚ} (hx : Covers a.A x)
    (hc : (∑ j, x j) ≤ 2 - a.δ) : x = a.primal := by
  have heq := le_antisymm hc (a.lp_bound hx)
  have ht := all_tight hx a.dual_tight (hc.trans_eq a.dual_cost.symm)
  have h0 := ht none
  rw [a.first] at h0
  have hs (b : Bool) (i : ι) := ht (some (b,i))
  simp only [a.next] at hs
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hhalf (b : Bool) : x (.inl b) = 1/2 := by
    cases b <;> linarith [hs true i, hs false i]
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at heq
  have hb (r : ι) : ∑ j, a.B r j * x (.inr j) = a.δ := by
    linarith [a.twice_G (fun j => x (.inr j)) r, hs true r, hhalf true]
  funext c
  rcases c with b | j
  · exact hhalf b
  · exact a.unique_solution (fun j => x (.inr j)) a.δ hb j

end Signs
end
end Precision
