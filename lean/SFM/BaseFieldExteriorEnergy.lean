module

public import SFM.BaseFieldExteriorMasks
public import SFM.BaseFieldMergePrice

/-!
# Residual mass is local on unchanged intervals

A mask constant throughout the scan has zero residual, even if the
fee on the interval is unnormalized. Thus a change of such a mask
does not affect the inequalities defining admissible comparison words.
-/

@[expose] public section
namespace SFM.BaseField.Slots
open Finset Interleave PriceTransport PriceTransport.Pass Widths
noncomputable section

variable {α ι Z : Type} [DecidableEq α] [DecidableEq ι] [Fintype ι]
    {l : List ι} {F G F' G' : Finset ι}
    (A : ι → Finset α) (f : Finset α → ℝ) (P : Finset α)

theorem UniformOn.zero (e : UniformOn l F) :
    scanResidual A id f P l F = 0 := by
  by_cases he : ∃ i ∈ l, i ∈ F
  · obtain ⟨i,hi,ha⟩ := he
    have ht : ∀ j ∈ l, id j ∈ F ↔ id j ∈ (univ : Finset ι) :=
      fun j hj => iff_of_true ((e i hi j hj).mp ha) (mem_univ _)
    rw [scanResidual_eq A id id f P l ht, scanResidual,Widths.residual,scan_sum,quotient,
      expand_univ,sub_eq_zero,priceScan]
    exact (scan_price_one A f P (fun _ _ ↦ by simp)).symm
  · push Not at he
    have ht : ∀ j ∈ l, id j ∈ F ↔ id j ∈ (∅ : Finset ι) :=
      fun j hj => iff_of_false (he j hj) (notMem_empty _)
    rw [scanResidual_eq A id id f P l ht]
    simp [scanResidual,Widths.residual,quotient,expand,cover]

theorem CompatibleOn.equal (e : CompatibleOn l F F') :
    scanResidual A id f P l F = scanResidual A id f P l F' := by
  rcases e with he | ⟨hu,hv⟩
  · exact scanResidual_eq A id id f P l he
  · rw [hu.zero A f P,hv.zero A f P]

variable [Fintype Z] {N : ℕ} {b u : ℝ} {q q' : ι → ℝ} {z z' : Z → ι → ℝ}

theorem Exterior.energy (e : Exterior N b u q z F G q' z' F' G' l) (h : ℝ) :
    scanWeighted A id f P N b u h q z F G l =
      scanWeighted A id f P N b u h q' z' F' G' l := by
  have hm : ∑ w, scanResidual A id f P l (Slots.masks N b u q z w) =
      ∑ w, scanResidual A id f P l (Slots.masks N b u q' z' w) :=
    sum_congr rfl fun w _ => (e.masks w).equal A f P
  have hr (S : Finset ι) : Widths.residual (quotient A P l id f) (coordinate A P id f l) S =
      scanResidual A id f P l S := rfl
  simp only [scanWeighted,weighted,pairEnergy,CountSort.energy,hr,
    e.left.zero A f P,e.left'.zero A f P,e.right.zero A f P,e.right'.zero A f P,hm]

end
end SFM.BaseField.Slots
