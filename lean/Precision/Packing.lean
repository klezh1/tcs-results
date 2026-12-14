module

public import Precision.Mask

/-! The packing LP uses the complementary sign matrix and a different
first row.  The objective error now has the opposite sign. -/

@[expose] public section
namespace Precision
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def Packs (A : I → J → ℚ) (x : J → ℚ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ 1

theorem packing_bound {A : I → J → ℚ} {x : J → ℚ} {y : I → ℚ}
    (hx : Packs A x) (hy : TightDual A y) : ∑ j, x j ≤ ∑ i, y i := by
  rw [← tight_dual_sum hy x]
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_left (hy.1 i).le (hx.2 i)

theorem packing_tight {A : I → J → ℚ} {x : J → ℚ} {y : I → ℚ}
    (hx : Packs A x) (hy : TightDual A y) (h : (∑ i, y i) ≤ ∑ j, x j) :
    ∀ i, ∑ j, A i j * x j = 1 := by
  have le : ∀ i ∈ univ, (∑ j, A i j * x j) * y i ≤ y i :=
    fun i _ => mul_le_of_le_one_left (hy.1 i).le (hx.2 i)
  have heq := (sum_eq_sum_iff_of_le le).mp
    (by rw [tight_dual_sum hy x]; exact le_antisymm (packing_bound hx hy) h)
  intro i
  apply mul_right_cancel₀ (hy.1 i).ne'
  rw [one_mul]
  exact heq i (mem_univ i)

theorem integer_cost_at_most_two {x : J → ℚ} (h : ZeroOne x)
    (hc : (∑ j, x j) < 3) : ∑ j, x j ≤ 2 := by
  rw [zero_one_card h] at hc ⊢
  have hn : (univ.filter fun j => x j = 1).card < 3 := by exact_mod_cast hc
  exact_mod_cast (show (univ.filter fun j => x j = 1).card ≤ 2 by omega)

namespace Signs
variable {ι : Type} [Fintype ι] (a : Signs ι)

def F (i j : ι) : ℚ := (1 - a.B i j) / 2

def P : Row ι → Col ι → ℚ
  | none, .inl _ => 0
  | none, .inr _ => 1
  | some (b, _), .inl c => if b = c then 1 else 0
  | some (_, i), .inr j => a.F i j

def ε : ℚ := 1/a.σ

def pack : Col ι → ℚ
  | .inl _ => (1+a.ε)/2
  | .inr j => a.u j * a.ε

def packDual : Row ι → ℚ
  | none => a.ε
  | some (_, i) => a.v i * a.ε

theorem pack_boolean : BooleanMatrix a.P := by
  rintro (_|⟨b,i⟩) (c|j)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · by_cases h : b = c <;> simp [P, h]
  · rcases a.signs i j with h | h <;> norm_num [P, F, h]

theorem pack_first (x : Col ι → ℚ) :
    (∑ j, a.P none j * x j) = ∑ j, x (.inr j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp [P]

theorem pack_next (x : Col ι → ℚ) (b : Bool) (i : ι) :
    (∑ j, a.P (some (b,i)) j * x j) =
    x (.inl b) + ∑ j, a.F i j * x (.inr j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  cases b <;> simp [P]

theorem twice_F (z : ι → ℚ) (i : ι) :
    2 * (∑ j, a.F i j * z j) = (∑ j, z j) - ∑ j, a.B i j * z j := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold F; ring

theorem twice_FT (z : ι → ℚ) (j : ι) :
    2 * (∑ i, a.F i j * z i) = (∑ i, z i) - ∑ i, z i * a.B i j := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold F; ring

theorem Fu (i : ι) :
    2 * (∑ j, a.F i j * a.u j) = a.σ - 1 := by
  rw [a.twice_F, a.Bu]
  rfl

theorem FTv (j : ι) :
    2 * (∑ i, a.F i j * a.v i) = a.σ - 1 := by
  rw [a.twice_FT, a.vB, a.sum_v]

theorem two_pack : Packs a.P pairCover ∧ ZeroOne (pairCover (ι := ι)) ∧
    ∑ j : Col ι, pairCover j = 2 := by
  refine ⟨⟨a.pair_is_cover.1.1, ?_⟩, a.pair_is_cover.2⟩
  rintro (_|⟨b,i⟩)
  · rw [a.pack_first]
    norm_num [pairCover]
  · rw [a.pack_next]
    simp [pairCover]

variable [Nonempty ι]

theorem ε_pos : 0 < a.ε := one_div_pos.mpr a.σ_pos

theorem ε_identity : a.σ * a.ε = 1 := by
  unfold ε
  have hp := a.σ_pos.ne'
  field_simp

theorem ε_lt (hs : 1 < a.σ) : a.ε < 1 := by
  have h := mul_lt_mul_of_pos_right hs a.ε_pos
  linarith [a.ε_identity]

theorem pack_cost : (∑ j, a.pack j) = 2 + a.ε := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [pack, ← sum_mul]
  change (1 + a.ε) / 2 + (1 + a.ε) / 2 + a.σ * a.ε = 2 + a.ε
  linarith [a.ε_identity]

theorem pack_dual_cost : (∑ i, a.packDual i) = 2 + a.ε := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [packDual, ← sum_mul, a.sum_v]
  linarith [a.ε_identity]

theorem pack_tight : ∀ i, ∑ j, a.P i j * a.pack j = 1 := by
  rintro (_|⟨b,i⟩)
  · rw [a.pack_first]
    simp only [pack, ← sum_mul]
    exact a.ε_identity
  · rw [a.pack_next]
    simp only [pack, ← mul_assoc, ← sum_mul]
    linarith [congrArg (fun t => t * a.ε) (a.Fu i), a.ε_identity]

theorem packing_dual_tight : TightDual a.P a.packDual := by
  constructor
  · rintro (_|⟨b,i⟩)
    · exact a.ε_pos
    · exact mul_pos (a.v_pos i) a.ε_pos
  · rintro (b|j)
    · rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
      cases b <;> simp [P, packDual, ← sum_mul, a.sum_v, a.ε_identity]
    · rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [P, packDual, one_mul, ← mul_assoc, ← sum_mul]
      linarith [congrArg (fun t => t * a.ε) (a.FTv j), a.ε_identity]

theorem pack_bound {x : Col ι → ℚ} (hx : Packs a.P x) : ∑ j, x j ≤ 2 + a.ε := by
  rw [← a.pack_dual_cost]
  exact packing_bound hx a.packing_dual_tight

theorem pack_integer_bound (hs : 1 < a.σ)
    {x : Col ι → ℚ} (hx : Packs a.P x) (hi : ZeroOne x) : ∑ j, x j ≤ 2 := by
  apply integer_cost_at_most_two hi
  linarith [a.pack_bound hx, a.ε_lt hs]

theorem pack_unique {x : Col ι → ℚ} (hx : Packs a.P x)
    (hc : 2 + a.ε ≤ ∑ j, x j) : x = a.pack := by
  have heq := le_antisymm (a.pack_bound hx) hc
  have ht := packing_tight hx a.packing_dual_tight (a.pack_dual_cost.trans_le hc)
  have h0 := ht none
  rw [a.pack_first] at h0
  have hs (b : Bool) (i : ι) := ht (some (b,i))
  simp only [a.pack_next] at hs
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at heq
  have hhalf (b : Bool) : x (.inl b) = (1+a.ε)/2 := by
    cases b <;> linarith [hs true i, hs false i]
  have hb (r : ι) : ∑ j, a.B r j * x (.inr j) = a.ε := by
    linarith [a.twice_F (fun j => x (.inr j)) r, hs true r, hhalf true]
  funext c
  rcases c with b | j
  · exact hhalf b
  · exact a.unique_solution (fun j => x (.inr j)) a.ε hb j

theorem pack_open (hs : 1 < a.σ) [Nontrivial ι] :
    ∀ j, 0 < a.pack j ∧ a.pack j < 1 := by
  rintro (c|j)
  · simp only [pack]
    constructor <;> linarith [a.ε_pos, a.ε_lt hs]
  · change 0 < a.u j * a.ε ∧ a.u j * a.ε < 1
    refine ⟨mul_pos (a.u_pos j) a.ε_pos, ?_⟩
    obtain ⟨k,hk⟩ := exists_ne j
    have hsum : a.u j + a.u k ≤ a.σ := by
      have hz := sum_le_sum_of_subset_of_nonneg
        (show ({j,k} : Finset ι) ⊆ univ from subset_univ _)
        (fun i _ _ => (a.u_pos i).le)
      simpa [Ne.symm hk, σ] using hz
    have h := mul_lt_mul_of_pos_right
      (show a.u j < a.σ by linarith [a.u_pos k]) a.ε_pos
    exact h.trans_eq a.ε_identity

end Signs
end
end Precision
