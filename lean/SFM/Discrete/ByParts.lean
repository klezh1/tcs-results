module

public import SFM.Discrete.Defs

/-!
Finite summation by parts for the cone test. At every point where the cone
is nonzero, both neighbors in each coordinate lie in the summation box.
Translating the nonzero terms moves each difference to the test without
any boundary contribution.
-/

@[expose] public section

namespace SFM.Discrete

open Finset

noncomputable section

variable {β : Type*} [AddCommGroup β]

private theorem sum_translate (s : Finset β) (p g : β → ℝ) (d : β)
    (hp : ∀ x, p x ≠ 0 → x ∈ s ∧ x + d ∈ s) :
    (∑ x ∈ s, p x * g (x + d)) = ∑ x ∈ s, p (x - d) * g x := by
  refine sum_bij_ne_zero (fun x _ _ => x + d) ?_ ?_ ?_ ?_
  · intro x _ hx
    exact (hp x (left_ne_zero_of_mul hx)).2
  · intro x _ _ y _ _ h
    exact add_right_cancel h
  · intro y _ hy
    refine ⟨y - d, (hp _ (left_ne_zero_of_mul hy)).1, ?_, sub_add_cancel y d⟩
    rwa [sub_add_cancel]
  · intro x _ _
    rw [add_sub_cancel_right]

private theorem central_by_parts (s : Finset β) (p g : β → ℝ) (d : β)
    (hp : ∀ x, p x ≠ 0 → x ∈ s ∧ x + d ∈ s ∧ x - d ∈ s) :
    (∑ x ∈ s, p x * (g (x + d) + g (x - d) - 2 * g x)) =
      ∑ x ∈ s, (p (x + d) + p (x - d) - 2 * p x) * g x := by
  have h₁ := sum_translate s p g d fun x hx => ⟨(hp x hx).1, (hp x hx).2.1⟩
  have h₂ := sum_translate s p g (-d) fun x hx =>
    ⟨(hp x hx).1, by rw [← sub_eq_add_neg]; exact (hp x hx).2.2⟩
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at h₂
  simp only [mul_sub, mul_add, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, h₁, h₂]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun x _ => by ring

variable {ι : Type*} [Fintype ι]

private theorem cone_support [Nonempty ι] (R : ℕ) (t : ℤ) (z : ι → ℤ)
    (hp : cone R t z ≠ 0) :
    |t| < (R : ℤ) ∧ radius z < R := by
  have h : 0 < (R : ℤ) - (speed ι : ℤ) * |t| - (radius z : ℤ) := by
    by_contra! hn
    exact hp (by simp [cone, max_eq_left hn])
  have hv : (1 : ℤ) ≤ speed ι := by exact_mod_cast speed_pos ι
  have ht := le_mul_of_one_le_left (abs_nonneg t) hv
  have ht₀ := abs_nonneg t
  omega

/-- Move the time difference to the cone, for any data on the integer line. -/
theorem cone_time_by_parts [Nonempty ι] (R : ℕ) (z : ι → ℤ) (g : ℤ → ℝ) :
    (∑ t ∈ span R, cone R t z * (g (t + 1) + g (t - 1) - 2 * g t)) =
      ∑ t ∈ span R, timeDiff (cone R) t z * g t := by
  refine central_by_parts (span R) (fun t => cone R t z) g 1 ?_
  intro t ht
  have h := abs_lt.mp (cone_support R t z ht).1
  simp only [span, mem_Icc]
  omega

variable [DecidableEq ι] [Nonempty ι]

private theorem cone_coord_by_parts (R : ℕ) (t : ℤ) (g : (ι → ℤ) → ℝ) (a : ι) :
    (∑ z ∈ cube ι R, cone R t z * central g z (unitVec a)) =
      ∑ z ∈ cube ι R, central (cone R t) z (unitVec a) * g z := by
  refine central_by_parts (cube ι R) (cone R t) g (unitVec a) ?_
  intro z hz
  have hr := (cone_support R t z hz).2
  have hu (j : ι) : 0 ≤ unitVec a j ∧ unitVec a j ≤ 1 := by
    unfold unitVec
    split <;> decide
  simp only [mem_cube, span, mem_Icc, Pi.add_apply, Pi.sub_apply]
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    have hj := (le_radius z j).trans_lt hr <;>
    have hv := hu j <;> omega

/-- Move the spatial Laplacian to the cone, one coordinate at a time. -/
theorem cone_space_by_parts (R : ℕ) (t : ℤ) (g : (ι → ℤ) → ℝ) :
    (∑ z ∈ cube ι R, cone R t z * laplace (fun _ => g) t z) =
      ∑ z ∈ cube ι R, laplace (cone R) t z * g z := by
  simp only [laplace, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := cube ι R)]
  exact sum_congr rfl fun a _ => cone_coord_by_parts R t g a

/-- Test the pointwise difference inequality against the nonnegative cone.
Both differences can then be evaluated on the cone itself. -/
theorem sum_by_parts (R : ℕ) (F G : ℤ → (ι → ℤ) → ℝ)
    (hd : ∀ t z, timeDiff F t z ≤ laplace G t z) :
    ∑ z ∈ cube ι R, ∑ t ∈ span R,
      (timeDiff (cone R) t z * F t z - laplace (cone R) t z * G t z) ≤ 0 := by
  have ht (z : ι → ℤ) :
      (∑ t ∈ span R, timeDiff (cone R) t z * F t z) =
        ∑ t ∈ span R, cone R t z * timeDiff F t z :=
    (cone_time_by_parts R z (fun t => F t z)).symm
  have hz (t : ℤ) :
      (∑ z ∈ cube ι R, laplace (cone R) t z * G t z) =
        ∑ z ∈ cube ι R, cone R t z * laplace G t z :=
    (cone_space_by_parts R t (G t)).symm
  simp only [sum_sub_distrib, ht]
  rw [sub_nonpos, sum_comm, sum_comm (s := cube ι R)]
  refine sum_le_sum fun t _ => ?_
  rw [hz]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hd t z)
    (Int.cast_nonneg (le_max_left _ _))

end

end SFM.Discrete
