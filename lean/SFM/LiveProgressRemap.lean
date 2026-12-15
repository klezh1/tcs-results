module

public import SFM.LiveProgressMeasured

/-!
# Reusing the transport certificate on renamed atoms

The set of attainable dual scores, including the dummy label,
is unchanged under a permutation of the ground. The finite
level representation proves the same fact for centered widths
without deciding a tie by the current name of its atom.
-/

@[expose] public section
namespace SFM.LiveProgress.Relabel
open Finset Transport Slab Widths
open scoped Classical
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {g : ι → ℝ} {g' : κ → ℝ} {D : ι → ι → ℝ} {D' : κ → κ → ℝ}

theorem scores_subset (hd : ∀ i j, D i j = D' (e i) (e j)) (hg : ∀ i, g i = g' (e i)) :
    scores D g ⊆ scores D' g' := by
  rintro u ⟨z,hz,rfl⟩
  refine ⟨z ∘ e.symm,fun i j => ?_,?_⟩
  · simpa only [Function.comp_apply,hd,e.apply_symm_apply] using hz (e.symm i) (e.symm j)
  · rw [← e.sum_comp (fun i => (z ∘ e.symm) i * g' i)]
    simp only [Function.comp_apply,e.symm_apply_apply,hg]

theorem transport (hd : ∀ i j, D i j = D' (e i) (e j)) (hg : ∀ i, g i = g' (e i)) :
    W D g = W D' g' := by
  have hs : scores D g = scores D' g' := by
    refine Set.Subset.antisymm (scores_subset e hd hg) (scores_subset e.symm ?_ ?_)
    · intro i j; rw [hd,e.apply_symm_apply,e.apply_symm_apply]
    · intro i; rw [hg,e.apply_symm_apply]
  rw [W,W,hs]

theorem with_dummy {C : Option ι → Option ι → ℝ} {C' : Option κ → Option κ → ℝ}
    (hd : ∀ i j, C i j = C' (i.map e) (j.map e)) (hg : ∀ i, g i = g' (e i)) :
    W C (balanced g) = W C' (balanced g') := by
  refine transport (Equiv.optionCongr e) hd ?_
  rintro (_|i)
  · change -(∑ i, g i) = -(∑ i, g' i)
    rw [← e.sum_comp g']
    simp only [hg]
  · exact hg i

variable {f : Finset ι → ℝ} {f' : Finset κ → ℝ}

theorem extension (hf : ∀ U, f U = f' (U.map e.toEmbedding))
    (hg : ∀ i, g i = g' (e i)) : lovasz f g = lovasz f' g' := by
  have hl : levels g = levels g' := by
    ext x
    simp only [levels,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨e i,(hg i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨e.symm i,by rw [hg,e.apply_symm_apply]⟩
  have hu : (univ : Finset ι).map e.toEmbedding = univ := by
    ext i
    exact iff_of_true (mem_map.mpr ⟨_,mem_univ _,e.apply_symm_apply i⟩) (mem_univ i)
  have ht (t : ℝ) : (upperSet g t).map e.toEmbedding = upperSet g' t := by
    ext i
    obtain ⟨a,rfl⟩ := e.surjective i
    change e.toEmbedding a ∈ _ ↔ _
    rw [mem_map',mem_upperSet,mem_upperSet,hg]
  simp only [lovasz,lowerScore,hl,hf,hu,ht]

theorem width (hf : ∀ U, f U = f' (U.map e.toEmbedding))
    (hg : ∀ i, g i = g' (e i)) {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, x i = y (e i)) :
    centeredWidth f g x = centeredWidth f' g' y := by
  have hp : ∀ i, (g+x) i = (g'+y) (e i) := fun i => congrArg₂ (· + ·) (hg i) (hx i)
  have hm : ∀ i, (g-x) i = (g'-y) (e i) := fun i => congrArg₂ (· - ·) (hg i) (hx i)
  rw [centeredWidth,centeredWidth,extension e hf hp,extension e hf hm,extension e hf hg]

end
end SFM.LiveProgress.Relabel
