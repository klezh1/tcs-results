module

public import SFM.BaseFieldEnergy
public import SFM.RepairLattice
public import SFM.PriceTransportCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Actual shifted mesh masks

An interval is subdivided into N coarse cells of width u. For each
phase, use the same one of m fine right endpoints in every cell.
Summing over all phases covers each fine endpoint once. The membership
count in a chain is an integer slot of width u.
-/

@[expose] public section
namespace SFM.BaseField.Slots
open Finset Folds Widths SlabSlack
noncomputable section

variable {α Z : Type} [Fintype α] [Fintype Z] {x y a b u δ : ℝ} {m N : ℕ}

def index (N : ℕ) (b u x : ℝ) :=
  (univ.filter fun i : Fin N => b + (i.val : ℝ) * u ≤ x).card

theorem bound (N : ℕ) (b u x : ℝ) : index N b u x ≤ N := by
  unfold index
  exact (card_filter_le _ _).trans_eq (by simp)

theorem membership (hu : 0 ≤ u) (b x : ℝ) (i : Fin N) :
    b + (i.val : ℝ) * u ≤ x ↔ i.val < index N b u x := by
  unfold index
  constructor
  · intro h
    have hs : Iic i ⊆ univ.filter (fun j : Fin N => b + (j.val : ℝ) * u ≤ x) := by
      intro j hj
      have hle : j.val ≤ i.val := (show j ≤ i from mem_Iic.mp hj)
      exact mem_filter.mpr ⟨mem_univ _,
        (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hu) _).trans h⟩
    have h₀ := card_le_card hs
    rwa [Fin.card_Iic] at h₀
  · intro h
    by_contra! hh
    have hs : univ.filter (fun j : Fin N => b + (j.val : ℝ) * u ≤ x) ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      by_contra! hle
      exact hh.not_ge ((add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (show i.val ≤ j.val from hle)) hu) _).trans (mem_filter.mp hj).2)
    exact h.not_ge ((card_le_card hs).trans_eq (Fin.card_Iio _))

/-- The right quantization interval uses the same origin for all
labels. The lower and upper inequalities also hold at the two ends
of the finite mesh. -/
theorem quantized (hu : 0 ≤ u) (hb : a ≤ b) (hb' : b ≤ a+u)
    (hx : a ≤ x) (hx' : x ≤ a + (N : ℝ) * u) :
    b + (index N b u x : ℝ)*u - u ≤ x ∧
    x ≤ b + (index N b u x : ℝ)*u := by
  let k := index N b u x
  have hk : k ≤ N := bound _ _ _ _
  constructor
  · rcases Nat.eq_zero_or_pos k with h | h
    · change b + (k:ℝ) * u - u ≤ x
      rw [h, Nat.cast_zero, zero_mul]
      linarith
    · let i : Fin N := ⟨k-1, by omega⟩
      have hh := (membership hu b x i).mpr (show k-1 < k by omega)
      have he : (i.val : ℝ) = (k:ℝ) - 1 := by
        change ((k-1 : ℕ):ℝ) = _
        rw [Nat.cast_sub h, Nat.cast_one]
      rw [he] at hh
      change b + (k:ℝ) * u - u ≤ x
      linarith
  · rcases hk.eq_or_lt with h | h
    · change x ≤ b + (k:ℝ) * u
      rw [h]
      linarith
    · exact le_of_not_ge (fun h' =>
        (lt_irrefl k) ((membership hu b x (⟨k,h⟩ : Fin N)).mp h'))

theorem diameter (hu : 0 ≤ u) (hb : a ≤ b) (hb' : b ≤ a+u)
    (hx : a ≤ x) (hx' : x ≤ a + (N : ℝ) * u)
    (hy : a ≤ y) (hy' : y ≤ a + (N : ℝ) * u)
    (he : index N b u x = index N b u y) : |x-y| ≤ u := by
  have h₁ := quantized hu hb hb' hx hx'
  have h₂ := quantized hu hb hb' hy hy'
  rw [he] at h₁
  rw [abs_le]
  constructor <;> linarith

/-- First threshold at phase j. -/
def first (a δ : ℝ) (j : Fin m) := tick a δ (j.val+1)

theorem first_range (hδ : 0 ≤ δ) (hu : u = (m:ℝ) * δ) (a : ℝ) (j : Fin m) :
    a ≤ first a δ j ∧ first a δ j ≤ a + u := by
  rw [first, tick, hu]
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show j.val+1 ≤ m from j.isLt)) hδ) _⟩

theorem block_sum (f : ℕ → ℝ) (N m : ℕ) :
    ∑ k ∈ range (N*m), f k =
      ∑ i ∈ range N, ∑ j ∈ range m, f (i*m+j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem shift_average {R : Finset ℝ} (hm : 0 < m) (hmesh : Mesh R a δ (N*m))
    (hu : u = (m:ℝ) * δ) (f : ℝ → ℝ) :
    (shifts hm).mean (fun j => u * ∑ i : Fin N, f (first a δ j + (i.val:ℝ)*u)) =
      sweep R a (tick a δ (N*m)) f := by
  have h₁ (i j : ℕ) :
      tick a δ (i*m+j+1) = tick a δ (j+1) + (i:ℝ)*u := by
    rw [tick,tick,hu]
    push_cast
    ring
  rw [Repair.mesh_sweep hmesh f,
    Fin.sum_univ_eq_sum_range (fun i => δ * f (tick a δ (i+1))), block_sum]
  simp only [h₁]
  rw [sum_comm]
  change (∑ j : Fin m, (1 / (m:ℝ)) * (u * ∑ i : Fin N,
    f (first a δ j + (i.val:ℝ)*u))) = _
  simp only [← mul_assoc,
    show 1 / (m:ℝ) * u = δ by rw [hu, one_div, inv_mul_cancel_left₀
      (show (m:ℝ) ≠ 0 by positivity)]]
  simp_rw [mul_sum]
  unfold first
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range N,
    δ * f (tick a δ (j+1) + (i:ℝ)*u))]
  exact sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range
    (fun i => δ * f (tick a δ (j.val+1) + (i:ℝ)*u)) N

end
end SFM.BaseField.Slots
