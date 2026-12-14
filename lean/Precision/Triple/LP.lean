module

public import JRP.Common
public import Mathlib.Data.Fintype.BigOperators

/-!
Rational fractional vertex cover and fractional matching on a finite
hypergraph with indexed edges. Pairing the two certificates proves
optimality without an appeal to LP duality.
-/

@[expose] public section
namespace Precision.Triple
open Finset

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

def load (e : E → Finset V) (x : E → ℚ) (v : V) : ℚ :=
  ∑ i, if v ∈ e i then x i else 0

def Matching (e : E → Finset V) (x : E → ℚ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ v, load e x v ≤ 1

def Cover (e : E → Finset V) (y : V → ℚ) : Prop :=
  (∀ v, 0 ≤ y v) ∧ ∀ i, 1 ≤ ∑ v ∈ e i, y v

theorem pair_sum (e : E → Finset V) (x : E → ℚ) (y : V → ℚ) :
    ∑ i, x i * (∑ v ∈ e i, y v) = ∑ v, load e x v * y v := by
  unfold load
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_mem, univ_inter, mul_sum]

theorem weak_duality {e : E → Finset V} {x : E → ℚ} {y : V → ℚ}
    (hx : Matching e x) (hy : Cover e y) : ∑ i, x i ≤ ∑ v, y v := by
  calc
    _ ≤ ∑ i, x i * (∑ v ∈ e i, y v) :=
      sum_le_sum fun i _ => le_mul_of_one_le_right (hx.1 i) (hy.2 i)
    _ = ∑ v, load e x v * y v := pair_sum e x y
    _ ≤ _ := sum_le_sum fun v _ => mul_le_of_le_one_left (hy.1 v) (hx.2 v)

/-- Double-count the weighted incidences in a uniform hypergraph. -/
theorem load_sum {e : E → Finset V} {k : ℕ} (he : ∀ i, (e i).card = k)
    (x : E → ℚ) : (k : ℚ) * ∑ i, x i = ∑ v, load e x v := by
  have eq := pair_sum e x (fun _ => 1)
  simp only [sum_const, he, nsmul_eq_mul, mul_one, ← sum_mul] at eq
  rwa [mul_comm]

end Precision.Triple
