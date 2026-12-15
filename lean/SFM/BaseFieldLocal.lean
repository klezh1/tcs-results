module

public import SFM.Intervals
public import SFM.BaseFieldOrder
import Mathlib.Tactic.Positivity

/-!
# Residual energy on disjoint intervals

At any fixed level of the merge tree, restrict each fine mask and each
priority mask to every participating node. The weighted sum of all local
residuals is at most the global starting residual. This needs tight
endpoints only. Nodes may run their own local improving paths afterwards.
-/

@[expose] public section
noncomputable section
namespace SFM
open Finset Widths SignBase Greedy Intervals

namespace CountSort

variable {α σ κ ι : Type*} [DecidableEq α] [Fintype α] [Fintype σ]
  {f : Finset α → ℝ} {y : α → ℝ}

/-- Projection to an interval of the current order. -/
def project (e : σ ↪ α) (A : Finset α) := univ.filter fun i ↦ e i ∈ A

omit [Fintype α] in
@[simp] theorem mem_project (e : σ ↪ α) (A : Finset α) (i : σ) :
    i ∈ project e A ↔ e i ∈ A := by simp [project]

private def bit (A : Finset α) (i : α) : ℝ := if i ∈ A then 1 else 0

private theorem loss_bit (he : f ∅ = 0) (A : Finset α) (y : α → ℝ) :
    Transport.loss f (bit A) y = Widths.residual f y A := by
  obtain ⟨p,hp⟩ := exists_sorted (bit A)
  have ht : ∀ i ∈ A, ∀ j, p.toEmbedding j < p.toEmbedding i → j ∈ A := by
    intro i hi j hj
    by_contra hn
    have h := hp j i hj
    simp [bit,hi,hn] at h
    exact not_le_of_gt zero_lt_one h
  have hd (z : α → ℝ) : ∑ i, bit A i * z i = ∑ i ∈ A, z i := by
    simp only [bit, ite_mul, one_mul, zero_mul, ← sum_filter,
      filter_mem_eq_inter, univ_inter]
  rw [Transport.loss,greedyOn_attains p.toEmbedding he _ hp,hd,hd,
    greedyOn_prefix p.toEmbedding f ht,he,sub_zero,Widths.residual]

variable [LinearOrder κ] {τ : κ → Type*} [∀ k, Fintype (τ k)] [∀ k, DecidableEq (τ k)]
  {P : κ → Finset α} {e : ∀ k, τ k ↪ α}

/-- Tightness suffices for adding the projected residuals. -/
theorem local_residuals (hf : IsSubmodular f) (he : f ∅ = 0) (hy : IsBase f y)
    (hc : Chain P e) (ht : Tight P e f y) (K : Finset κ) (A : Finset α) :
    ∑ k ∈ K, Widths.residual (minor (e k) f (P k)) (y ∘ e k) (project (e k) A) ≤
      Widths.residual f y A := by
  have hp (k : κ) : bit A ∘ e k = bit (project (e k) A) := by
    ext i
    simp only [bit,Function.comp_apply,mem_project]
  have h := local_losses hf he hy hc ht K (bit A)
  rw [loss_bit he] at h
  simp_rw [hp,loss_bit (minor_empty _ _ _)] at h
  exact h

theorem local_energy [Fintype ι] (hf : IsSubmodular f) (he : f ∅ = 0) (hy : IsBase f y)
    (hc : Chain P e) (ht : Tight P e f y) (K : Finset κ) (M : ι → Finset α) :
    ∑ k ∈ K, energy (project (e k) ∘ M) (minor (e k) f (P k)) (y ∘ e k) ≤
      energy M f y := by
  simp only [energy,Function.comp_apply]
  rw [sum_comm]
  exact sum_le_sum fun i _ ↦ local_residuals hf he hy hc ht K (M i)

end CountSort

namespace BaseField.Slots
open CountSort

variable {α σ Z κ : Type} [Fintype α] [DecidableEq α] [Fintype σ] [Fintype Z]
    {f : Finset α → ℝ} {y : α → ℝ}

omit [Fintype Z] in
theorem project_masks (e : σ ↪ α) (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) :
    project e ∘ masks N b u q z = masks N b u (q ∘ e) (fun v ↦ z v ∘ e) := by
  ext v i
  simp only [Function.comp_apply,mem_project,masks,mem_upperSet,score]
  split <;> rfl

variable [LinearOrder κ] {τ : κ → Type} [∀ k, Fintype (τ k)] [∀ k, DecidableEq (τ k)]
  {P : κ → Finset α} {e : ∀ k, τ k ↪ α} {h u : ℝ}

/-- Sum the starting budgets at disjoint merge nodes of a given depth. -/
theorem local_weighted (hf : IsSubmodular f) (he : f ∅ = 0) (hy : IsBase f y)
    (hc : Chain P e) (ht : Tight P e f y) (K : Finset κ) (N : ℕ) (b : ℝ)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (q : α → ℝ) (z : Z → α → ℝ) (F G : Finset α) :
    ∑ k ∈ K, weighted N b u h (q ∘ e k) (fun v ↦ z v ∘ e k)
      (project (e k) F) (project (e k) G) (minor (e k) f (P k)) (y ∘ e k) ≤
      weighted N b u h q z F G f y := by
  have hM := local_energy hf he hy hc ht K (masks N b u q z)
  simp_rw [project_masks] at hM
  have hm : 0 ≤ mult Z := Nat.cast_nonneg _
  simp only [weighted,pairEnergy,sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (local_residuals hf he hy hc ht K F) zero_le_two)
    (local_residuals hf he hy hc ht K G)) (by positivity))
    (mul_le_mul_of_nonneg_left hM hu)

end BaseField.Slots
end SFM
end

