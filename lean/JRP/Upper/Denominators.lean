module

public import JRP.Upper.Configs

/-!
Clearing the denominators of a finite configuration plan and of a
rational order price. The two scales are independent. A configuration
contributes its entire integer weight once to each row it covers.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {T : ℕ} {A : Finset ι} {lo hi : ι → ℕ}

/-- Multiplying by all denominators also works for the empty family,
whose common denominator is one. -/
private theorem clear_weights {α : Type} (I : Finset α) (w : α → ℚ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ∃ (a : α → ℕ) (D : ℕ), 0 < D ∧ ∀ i ∈ I, (a i : ℚ) = D * w i := by
  let den (i : α) := (w i).den
  let a (i : α) := (∏ j ∈ I.erase i, den j) * (w i).num.toNat
  have hpos (S : Finset α) : 0 < ∏ i ∈ S, den i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi]
      exact Nat.mul_pos (w i).den_pos ih
  refine ⟨a, ∏ i ∈ I, den i, hpos I, ?_⟩
  intro i hi
  have hnum : ((w i).num.toNat : ℚ) = (w i).num := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hw i hi))]
  unfold a
  rw [← prod_erase_mul I den hi, Nat.cast_mul, Nat.cast_mul, mul_assoc, hnum]
  exact congrArg (fun z : ℚ => (↑(∏ j ∈ I.erase i, den j) : ℚ) * z)
    (Rat.den_mul_eq_num (w i)).symm

private theorem total_units (P : Plan T A lo hi) (a : ℕ → ℕ) (i : ι) :
    total T (units P a) i = ∑ j ∈ P.indices with i ∈ P.W j, a j := by
  unfold total mass units
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  by_cases h : i ∈ P.W j
  · simp [h, sum_ite_eq, P.valid j hj]
  · simp [h]

theorem rational_units (P : Plan T A lo hi) : ∃ (a : ℕ → ℕ) (K : ℕ), 0 < K ∧
    (∀ j ∈ P.indices, (a j : ℚ) = K * P.val j) ∧
    (∀ i ∈ A, K ≤ total T (units P a) i) := by
  obtain ⟨a, K, hK, ha⟩ := clear_weights P.indices P.val P.nonneg
  refine ⟨a, K, hK, ha, ?_⟩
  intro i hi
  rw [total_units]
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_sum]
  calc
    (K : ℚ) = K * (1 : ℚ) := (mul_one _).symm
    _ ≤ K * ∑ j ∈ P.indices with i ∈ P.W j, P.val j :=
      mul_le_mul_of_nonneg_left (P.cover i hi) (Nat.cast_nonneg _)
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => (ha j (mem_filter.mp hj).1).symm

theorem units_legal (P : Plan T A lo hi) (a : ℕ → ℕ) {t : ℕ} {i : ι}
    (hp : 0 < units P a t i) : i ∈ A ∧ lo i ≤ t ∧ t ≤ hi i := by
  unfold units at hp
  obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  split at hne
  next h => simpa only [h.1] using P.legal j hj i h.2
  next => exact (hne rfl).elim

theorem price_units [Fintype ι] [DecidableEq ι] {f : Finset ι → ℚ} (hf : RatOK f) :
    ∃ (g : Rate ι) (D : ℕ), 0 < D ∧ OK g ∧ ∀ S, (g S : ℚ) = D * f S := by
  let I := (univ : Finset ι).powerset
  have hnonneg (S : Finset ι) (_ : S ∈ I) : 0 ≤ f S := by
    rw [← hf.nil]
    exact hf.mono (empty_subset _)
  obtain ⟨g, D, hD, hg⟩ := clear_weights I f hnonneg
  have he (S : Finset ι) := hg S (mem_powerset.mpr (subset_univ _))
  refine ⟨g, D, hD, ?_, he⟩
  constructor
  · apply Nat.cast_injective (R := ℚ)
    rw [he, hf.nil, mul_zero, Nat.cast_zero]
  · intro S U hSU
    apply (Nat.cast_le (α := ℚ)).mp
    rw [he, he]
    exact mul_le_mul_of_nonneg_left (hf.mono hSU) (Nat.cast_nonneg _)
  · intro S U
    apply (Nat.cast_le (α := ℚ)).mp
    rw [Nat.cast_add, Nat.cast_add, he, he, he, he, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hf.sub S U) (Nat.cast_nonneg _)

end
end JRP.Upper
