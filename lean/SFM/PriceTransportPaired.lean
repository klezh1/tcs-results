module
public import SFM.PriceTransportEnergy
public import SFM.Competitor

/-!
# Symmetric cost of cuts of mask signatures

Adjoining all complements leaves the signatures unchanged and makes
the membership count constant. This applies to arbitrary families of
masks, even if they are not nested.
-/

@[expose] public section

noncomputable section
namespace SFM.CountSort

open Finset Widths Competitor SignBase

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
  {f : Finset α → ℝ} (M : ι → Finset α)

def paired : ι ⊕ ι → Finset α := Sum.elim M (fun m ↦ (M m)ᶜ)

theorem paired_count (i : α) : count (paired M) i = Fintype.card ι := by
  rw [count, card_filter, Fintype.sum_sum_type, ← sum_add_distrib]
  calc
    _ = ∑ _m : ι, (1 : ℕ) := by
      refine sum_congr rfl ?_
      intro m _
      by_cases h : i ∈ M m <;> simp [paired, h]
    _ = _ := by simp

theorem paired_energy (he : f ∅ = 0) {y : α → ℝ} (hy : IsBase f y) :
    energy (paired M) f y = ∑ m, cutWidth f (M m) := by
  rw [energy, Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  have h := sum_add_sum_compl (M i) y
  rw [hy.2] at h
  simp only [paired, Sum.elim_inl, Sum.elim_inr, residual, cutWidth]
  linarith only [h, he]

omit [Fintype ι] in
theorem paired_cut {A : Finset α} (ha : TileCut M A) :
    TileCut (paired M) A :=
  fun i j hij ↦ ha i j (fun m ↦ hij (.inl m))

/-- A bit of any coding of signatures is a cut of this form. -/
theorem signature_bound (hf : IsSubmodular f) (he : f ∅ = 0)
    (A : Finset α) (ha : TileCut M A) :
    cutWidth f A ≤ (4 * ∑ m, cutWidth f (M m)) *
      ((Nat.clog 2 (Fintype.card α ^ 2) : ℝ) + 1) := by
  let r := (Fintype.equivFin α).toEmbedding
  have h := width_bound (paired M) hf he
    (fun i j ↦ (paired_count M i).trans (paired_count M j).symm)
    (isBase_greedyOn r hf he) A (paired_cut M ha)
  rw [paired_energy M he (isBase_greedyOn r hf he)] at h
  rwa [cutWidth, he, sub_zero]

end SFM.CountSort
