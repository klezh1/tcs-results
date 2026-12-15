module
public import SFM.RelativeGainUniform
public import SFM.SparseLive

/-!
# Activation probabilities in the global coefficient alphabet

The global numerical menu already includes all dyadics with a bounded
denominator. All sparse profiles produced by the series share a single
ceiling, independently of the strips selected and their observed values.
-/

@[expose] public section
namespace SFM
open Finset
open scoped Classical
noncomputable section

namespace FiniteMenu.Global

variable {n d j : ℕ} (M : Global n)

theorem dyadic_mem (h : 2^j ≤ M.bound) : Trial.dyadic j ∈ M.numbers := by
  have hb : 0 < M.bound := Nat.succ_pos _
  have hc : Trial.dyadic j ∈ rationals M.bound := by
    let a : Fin (2*M.bound+1) := ⟨M.bound+1, by omega⟩
    let b : Fin (M.bound+1) := ⟨2^j,Nat.lt_succ_of_le h⟩
    refine mem_image.mpr ⟨(a,b), mem_univ _, ?_⟩
    change (((a.val : ℤ) - M.bound : ℤ) : ℚ) / (b.val : ℚ) = Trial.dyadic j
    simp [a,b,Trial.dyadic]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hc)))

theorem activation_mem (h : 2^d ≤ M.bound) (b z : ℝ) :
    ∃ a ∈ M.numbers, BaseField.activation d b z = (a : ℝ) := by
  have hd := BaseField.roundIndex_le d b z
  refine ⟨_, M.dyadic_mem ((Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans h), ?_⟩
  simp [BaseField.activation,Trial.dyadic]

end FiniteMenu.Global

namespace Sparse.Parity.Plan

variable {α ι σ β Ω : Type} [DecidableEq α] [DecidableEq ι]
  [Fintype α] [Fintype ι] [Fintype σ] [LinearOrder β]
  {D : Slab.Layout α ι σ} {ord : α ↪ β} {t : Slab.Scale ι}
  (A : LiveProgress.Frame D ord t Ω)
  {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι} {φ : ℕ → ι → ℝ}
  {ζ δ : ℝ} {P : Plan D.q φ K m h R ζ U δ k}
  (Q : P.Decision A.ν.support (oracle A))
  {n : ℕ} (M : FiniteMenu.Global n)

theorem in_menu (i : Families K) (hh : 2^(cutoff (h i.1)) ≤ M.bound) (j : Rows m) :
    ∃ a ∈ M.numbers, (windows A Q i).prob j = (a : ℝ) := by
  change ∃ a ∈ M.numbers, Q.prob i j = (a : ℝ)
  rw [Decision.prob]
  split
  · exact ⟨0,M.zero,by simp⟩
  · exact M.activation_mem hh _ _

/-- The sparse fold uses an integral number of quarter-periods. -/
theorem quarter_cutoff (t i : ℕ) : cutoff (quarter t i) = t - (i + 1) + 3 := by
  unfold cutoff quarter
  rw [show 8 * 2 ^ (t - (i+1)) = 2 ^ (t - (i+1) + 3) by rw [pow_add, mul_comm]; rfl,
    Nat.clog_pow _ _ (by decide)]

/-- A uniform ceiling for series constructed with a grid depth bounded
by the same logarithm as the height list. -/
theorem series_limit {d : ℕ} (hd : d ≤ Nat.clog 2 (n^2))
    (j : HeightIndex n) (i : ℕ) :
    2 ^ cutoff (quarter (d+j.val) i) ≤ 2 ^ (2*Nat.clog 2 (n^2)+3) := by
  rw [quarter_cutoff]
  have hj : j.val ≤ Nat.clog 2 (n^2) := Nat.le_of_lt_succ j.isLt
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem series_in_menu {d : ℕ} (hd : d ≤ Nat.clog 2 (n^2))
    (j : HeightIndex n) (hh : h = quarter (d+j.val))
    (hl : 2 ^ (2*Nat.clog 2 (n^2)+3) ≤ M.bound) (i : Families K) (u : Rows m) :
    ∃ a ∈ M.numbers, (windows A Q i).prob u = (a : ℝ) := by
  apply in_menu A Q M i _ u
  rw [hh]
  exact (series_limit hd j i.1).trans hl

end Sparse.Parity.Plan
end
end SFM
