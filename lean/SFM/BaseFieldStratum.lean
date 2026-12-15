module

public import SFM.BaseFieldRamps
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One primary scale

The clipped distance coordinates and the chosen public thresholds are
kept separately. Each slot may use its own coordinate, allowing the
fresh coordinates to vanish away from the marks. The witness statement
also applies when every coordinate is perturbed by up to one bin width.
-/

@[expose] public section
namespace SFM.BaseField
open Finset
noncomputable section

def bins (N : ℕ) := 512 * Sparse.levels N
abbrev RampSlot (N : ℕ) := Sparse.Slot N × Fin (2 * bins N)

theorem bins_pos (N : ℕ) : 0 < bins N := by
  unfold bins Sparse.levels
  positivity

variable {α : Type*} [Fintype α] {μ : α → α → ℝ} {A a : ℝ}

structure Stratum (μ : α → α → ℝ) (a A : ℝ) where
  x : RampSlot (Fintype.card α) → α → ℝ
  t : RampSlot (Fintype.card α) → ℝ
  range : ∀ z i, 0 ≤ x z i ∧ x z i ≤ 2 * a
  lip : ∀ z i j, |x z i - x z j| ≤ μ i j
  sparse : ∀ z, A * ((transition (x z) (t z) (a/A)).card : ℝ) ≤
    2 * bins (Fintype.card α) * (Fintype.card α : ℝ)
  witness : ∀ i j, a ≤ μ i j → ∃ z,
    (x z i + a / bins (Fintype.card α) ≤ t z ∧
      t z + a / A + a / bins (Fintype.card α) ≤ x z j) ∨
    (x z j + a / bins (Fintype.card α) ≤ t z ∧
      t z + a / A + a / bins (Fintype.card α) ≤ x z i)

theorem stratum_exists [DecidableEq α] (h : Anchor.Geometry univ μ)
    (ha : 0 < a) (hA : 2 * (bins (Fintype.card α) : ℝ) ≤ A) :
    Nonempty (Stratum μ a A) := by
  obtain ⟨v, hv, hl, hg⟩ := Sparse.clipped h (H := 2*a) (by positivity)
  choose t ht hw using fun z =>
    thresholds (v z) ha (bins_pos (Fintype.card α)) hA (hv z)
  refine ⟨⟨fun z => v z.1, fun z => t z.1 z.2, fun z => hv z.1, fun z => hl z.1,
    fun z => ht _ _, ?_⟩⟩
  intro i j hij
  obtain ⟨z,hz⟩ := hg i j (by linarith)
  have he : 4 * (a / bins (Fintype.card α)) ≤
      2*a / (16 * (Sparse.levels (Fintype.card α) : ℝ)) := by
    unfold bins
    push_cast
    have hp : 0 < (Sparse.levels (Fintype.card α) : ℝ) := by unfold Sparse.levels; positivity
    field_simp
    linarith
  have hh := he.trans hz
  rcases le_total (v z i) (v z j) with h₁ | h₁
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁)] at hh
    obtain ⟨k, hk⟩ := hw z i j hh
    exact ⟨(z,k), Or.inl hk⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at hh
    obtain ⟨k, hk⟩ := hw z j i hh
    exact ⟨(z,k), Or.inr hk⟩

def plateauPair (a x y : ℝ) := (x = 0 ∧ y = a) ∨ (y = 0 ∧ x = a)

theorem plateau_gap {x y : ℝ} (ha : 0 ≤ a) (h : plateauPair a x y) : |x-y| = a := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [abs_of_nonneg ha]

namespace Stratum
variable (S : Stratum μ a A)

def raw (z : RampSlot (Fintype.card α)) (i : α) := ramp a A (S.t z) (S.x z i)

theorem raw_range (ha : 0 ≤ a) (z : RampSlot (Fintype.card α)) (i : α) :
    0 ≤ S.raw z i ∧ S.raw z i ≤ a := ramp_bounds ha _ _ _

theorem raw_lip (hA : 0 ≤ A) (z : RampSlot (Fintype.card α)) (i j : α) :
    |S.raw z i - S.raw z j| ≤ A * μ i j :=
  (ramp_lipschitz hA _ _ _ _).trans (mul_le_mul_of_nonneg_left (S.lip _ _ _) hA)

theorem raw_sparse (ha : 0 ≤ a) (hA : 0 < A) (z : RampSlot (Fintype.card α)) :
    A * (((univ.filter fun i => 0 < S.raw z i ∧ S.raw z i < a).card) : ℝ) ≤
      2 * bins (Fintype.card α) * (Fintype.card α : ℝ) := by
  apply le_trans _ (S.sparse z)
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hu, hs, hs'⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hu, ?_, ?_⟩
  · by_contra! he
    exact hs.ne' (ramp_left ha hA.le he)
  · by_contra! he
    exact hs'.ne (ramp_right hA he)

theorem stable (ha : 0 ≤ a) (hA : 0 < A)
    (x : RampSlot (Fintype.card α) → α → ℝ)
    (hx : ∀ z i, |x z i - S.x z i| ≤ a / bins (Fintype.card α))
    (i j : α) (hij : a ≤ μ i j) :
    ∃ z, plateauPair a (ramp a A (S.t z) (x z i)) (ramp a A (S.t z) (x z j)) := by
  obtain ⟨z, hz⟩ := S.witness i j hij
  have hi := abs_le.mp (hx z i)
  have hj := abs_le.mp (hx z j)
  refine ⟨z, ?_⟩
  rcases hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨ramp_left ha hA.le (by linarith), ramp_right hA (by linarith)⟩
  · exact Or.inr ⟨ramp_left ha hA.le (by linarith), ramp_right hA (by linarith)⟩

theorem raw_witness (ha : 0 ≤ a) (hA : 0 < A)
    (i j : α) (hij : a ≤ μ i j) :
    ∃ z, plateauPair a (S.raw z i) (S.raw z j) :=
  S.stable ha hA S.x (fun _ _ => by simp; positivity) i j hij

end Stratum
end
end SFM.BaseField
