module

public import SFM.BaseFieldStratum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Seeds for a primary field that survives resets

One seed uses fewer than a third of the available threshold slots.
It has a factor two of Lipschitz slack and enough room on each side
of a witness to absorb a move within the near region. The same
construction supplies the two fresh orientations.
-/

@[expose] public section
namespace SFM.BaseField.Frozen
open Finset
noncomputable section

def count (n : ℕ) := 144 * Sparse.levels n

def step (n : ℕ) (a : ℝ) := a / bins n

def radius (n : ℕ) (a A : ℝ) := 2 * step n a + a / A

abbrev Port (n : ℕ) := Sparse.Slot n × Fin (2 * count n)

def gap (a A r t x y : ℝ) := x + r ≤ t ∧ t + a/A + r ≤ y

variable {a A : ℝ} {n : ℕ}

theorem count_pos (n : ℕ) : 0 < count n := by unfold count Sparse.levels; positivity

theorem step_pos (n : ℕ) (ha : 0 < a) : 0 < step n a :=
  div_pos ha (Nat.cast_pos.mpr (bins_pos n))

theorem count_le (n : ℕ) : 2 * count n ≤ bins n := by unfold count bins; omega

theorem enough (hA : 2 * (bins n : ℝ) ≤ A) : 0 < A :=
  lt_of_lt_of_le (mul_pos zero_lt_two (Nat.cast_pos.mpr (bins_pos n))) hA

theorem radius_small (ha : 0 < a) (hA : 2 * (bins n : ℝ) ≤ A) :
    radius n a A ≤ 5 * step n a / 2 := by
  have h := div_le_div_of_nonneg_left ha.le
    (mul_pos zero_lt_two (Nat.cast_pos.mpr (bins_pos n))) hA
  have he : a / (2 * (bins n : ℝ)) = step n a / 2 := by
    have hp : 0 < (bins n : ℝ) := Nat.cast_pos.mpr (bins_pos _)
    unfold step
    field_simp
  rw [he] at h
  unfold radius
  linarith only [h]

theorem radius_pair (ha : 0 < a) (hA : 2 * (bins n : ℝ) ≤ A) :
    radius n a A + radius n a A ≤ a/16 := by
  have hp : (512:ℝ) ≤ bins n := by
    exact_mod_cast show 512 ≤ bins n by unfold bins Sparse.levels; omega
  have h : step n a ≤ a / 512 :=
    div_le_div_of_nonneg_left ha.le (by norm_num) hp
  linarith only [h,radius_small ha hA,ha]

theorem margin (ha : 0 < a) (hA : 2 * (bins n : ℝ) ≤ A) :
    radius n a A + step n a ≤ a / count n := by
  have he : 7 * step n a / 2 ≤ a / count n := by
    have hp : 0 < (Sparse.levels n : ℝ) := by unfold Sparse.levels; positivity
    unfold step count bins
    push_cast
    field_simp
    linarith
  linarith only [he,radius_small ha hA]

variable {α : Type*} [Fintype α] {ν : α → α → ℝ}

structure Seed (ν : α → α → ℝ) (a A : ℝ) where
  x : Port (Fintype.card α) → α → ℝ
  t : Port (Fintype.card α) → ℝ
  range : ∀ z i, 0 ≤ x z i ∧ x z i ≤ 2*a
  lip : ∀ z i j, 2 * |x z i - x z j| ≤ ν i j
  sparse : ∀ z, A * ((transition (x z) (t z) (a/A)).card : ℝ) ≤
    2 * count (Fintype.card α) * (Fintype.card α : ℝ)
  witness : ∀ i j, 15*a/32 ≤ ν i j → ∃ z,
    gap a A (a / count (Fintype.card α)) (t z) (x z i) (x z j) ∨
    gap a A (a / count (Fintype.card α)) (t z) (x z j) (x z i)

theorem seed [DecidableEq α] (h : Anchor.Geometry univ ν)
    (ha : 0 < a) (hA : 2 * (bins (Fintype.card α) : ℝ) ≤ A) : Nonempty (Seed ν a A) := by
  obtain ⟨v,hv,hl,hg⟩ := Sparse.clipped h (H := 15*a/16) (by positivity)
  let x := fun z i ↦ v z i / 2
  have hx (z i) : 0 ≤ x z i ∧ x z i ≤ 2*a := by
    unfold x
    exact ⟨div_nonneg (hv _ _).1 zero_le_two,by linarith only [(hv z i).2,ha]⟩
  have hA' : 2 * (count (Fintype.card α) : ℝ) ≤ A := by
    apply le_trans _ hA
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by have := count_le (Fintype.card α); omega))
      zero_le_two
  choose t ht hw using fun z ↦ thresholds (x z) ha (count_pos _) hA' (hx z)
  refine ⟨⟨fun z ↦ x z.1,fun z ↦ t z.1 z.2,fun z ↦ hx z.1,?_,fun z ↦ ht _ _,?_⟩⟩
  · intro z i j
    change 2 * |v z.1 i / 2 - v z.1 j / 2| ≤ ν i j
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ two_ne_zero]
    exact hl _ _ _
  · intro i j hij
    obtain ⟨z,hz⟩ := hg i j (by linarith only [hij])
    have he : 8 * (a / count (Fintype.card α)) ≤
        (15*a/16) / (16 * (Sparse.levels (Fintype.card α) : ℝ)) := by
      have hp : 0 < (Sparse.levels (Fintype.card α) : ℝ) := by unfold Sparse.levels; positivity
      unfold count
      push_cast
      field_simp
      linarith
    have hh := he.trans hz
    rcases le_total (v z i) (v z j) with h₁ | h₁
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁)] at hh
      obtain ⟨k,hk⟩ := hw z i j (by unfold x; linarith only [hh])
      exact ⟨(z,k),Or.inl hk⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at hh
      obtain ⟨k,hk⟩ := hw z j i (by unfold x; linarith only [hh])
      exact ⟨(z,k),Or.inr hk⟩

end
end SFM.BaseField.Frozen
