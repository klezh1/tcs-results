module

public import SFM.FiniteMenuOffsets
public import SFM.FiniteMenuStock
public import Mathlib.Data.Int.Interval

/-!
# Coefficients for every local dimension

We bound the integer coefficients of a centerpoint comparison, including
the sum over coincident projected addresses. This yields a single finite
alphabet valid for *any* local finite type whose cardinality is bounded.
No enumeration of types or of real centerpoints is required.
-/

@[expose] public section
namespace SFM.FiniteMenu.Local

open Finset Kernels Centerpoint SignOracle
open scoped Classical
noncomputable section

variable {β : Type} [Fintype β] [DecidableEq β] {n : ℕ}

/-- This coarse bound counts the entire virtual table. Its magnitude
affects neither the query count nor the signal count. -/
def radius (n : ℕ) : ℕ := 2 ^ n * (n + 2) + 4

def alphabet (n : ℕ) : Finset ℚ :=
  (Icc (-(radius n : ℤ)) (radius n : ℤ)).image Int.cast

theorem mem_alphabet {z : ℤ} (hz : |z| ≤ (radius n : ℤ)) : (z : ℚ) ∈ alphabet n :=
  mem_image.mpr ⟨z, mem_Icc.mpr (abs_le.mp hz), rfl⟩

theorem zero_mem_alphabet (n : ℕ) : (0 : ℚ) ∈ alphabet n := by
  simpa only [Int.cast_zero] using mem_alphabet (z := 0) (n := n) (by simp)

private theorem bounded_sum {ι : Type} {s : Finset ι} {f : ι → ℤ} {b k : ℕ}
    (hf : ∀ i ∈ s, |f i| ≤ (b : ℤ)) (hk : s.card ≤ k) :
    |∑ i ∈ s, f i| ≤ ((k * b : ℕ) : ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)

omit [Fintype β] in
private theorem unit_bound (S T : Finset β) :
    0 ≤ unitCoeff S T ∧ unitCoeff S T ≤ 1 := by
  unfold unitCoeff
  split <;> omega

omit [Fintype β] in
private theorem single (S T U : Finset β) : |unitCoeff S U - unitCoeff T U| ≤ (1 : ℤ) := by
  have := unit_bound S U
  have := unit_bound T U
  rw [abs_le]
  omega

theorem coeff_bound (hn : Fintype.card β ≤ n) (b : Test β) (U : Finset β) :
    |coeff b U| ≤ ((n + 2 : ℕ) : ℤ) := by
  rcases b with ⟨S,T⟩ | ⟨r,S,P⟩
  · rw [coeff]
    have := single S T U
    omega
  · let A : β → Finset β := fun i => univ.filter fun j => r j < r i
    let f := fun i => unitCoeff (insert i (A i)) U - unitCoeff (A i) U
    have hf : ∀ i ∈ S, |f i| ≤ ((1 : ℕ) : ℤ) := fun i _ => single _ _ _
    have h := bounded_sum hf ((card_le_univ S).trans hn)
    have h₀ := unit_bound ∅ U
    have h₁ := unit_bound P U
    change |unitCoeff ∅ U + ∑ i ∈ S, f i - unitCoeff P U| ≤ _
    rw [abs_le] at h ⊢
    omega

omit [DecidableEq β] in
theorem table_size (hn : Fintype.card β ≤ n) : Fintype.card (Finset β) ≤ 2 ^ n := by
  rw [Fintype.card_finset]
  exact Nat.pow_le_pow_right (by decide) hn

theorem test_bound (hn : Fintype.card β ≤ n) (φ : Projection β)
    (K : Finset (Finset β)) (b : Test β) (U : Finset β) :
    |testCoeff φ K b U| ≤ (radius n : ℤ) := by
  unfold testCoeff
  refine (bounded_sum (b := n+2) (k := 2^n) ?_ ((card_le_univ K).trans (table_size hn))).trans ?_
  · intro i _
    split
    · exact coeff_bound hn b i
    · rw [abs_zero]
      exact Int.natCast_nonneg _
  · unfold radius
    omega

private theorem price_bound (r : Ranking β) (W : Witnesses β) (i : β) (U : Finset β) :
    |priceCoeff r W i U| ≤ (radius n : ℤ) := by
  have bound (P : Finset β) : 0 ≤ prefixCoeff W P U ∧ prefixCoeff W P U ≤ 2 := by
    have := unit_bound (W (true, P)) U
    have := unit_bound (W (false, P)) U
    unfold prefixCoeff
    omega
  let P := univ.filter fun j => r j < r i
  have := bound P
  have := bound (insert i P)
  change |prefixCoeff W (insert i P) U - prefixCoeff W P U| ≤ _
  unfold radius
  rw [abs_le]
  omega

theorem menu_alphabet (hn : Fintype.card β ≤ n) (i : SignMenu.Index β) (U : Finset β) :
    ((SignMenu.menu β).form i).coeff U ∈ alphabet n := by
  simp only [SignMenu.menu]
  split
  · exact mem_alphabet (test_bound hn _ _ _ _)
  · exact zero_mem_alphabet n

theorem small_bound (hn : Fintype.card β ≤ n) {a : Form (Finset β)}
    (ha : a ∈ small β) : a.constant = 0 ∧ ∀ U, a.coeff U ∈ alphabet n := by
  rcases mem_union.mp ha with ha | ha
  · rcases mem_union.mp ha with ha | ha
    · rcases mem_union.mp ha with ha | ha
      · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        exact ⟨rfl, menu_alphabet hn i⟩
      · obtain ⟨i, _, _⟩ := mem_image.mp ha
        exact i.elim
    · obtain ⟨i, _, _⟩ := mem_image.mp ha
      exact i.elim
  · obtain ⟨⟨r,W,i⟩, _, rfl⟩ := mem_image.mp ha
    exact ⟨rfl, fun U => mem_alphabet (price_bound r W i U)⟩

end
end SFM.FiniteMenu.Local
