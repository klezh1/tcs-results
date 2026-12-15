module

public import SFM.InternalPricePadding

/-!
# Ordering disjoint windows with possibly empty intervals

We sort by twice the midpoint. An empty interval tied at a boundary
appears between the two incident nonempty windows. Coincident empty
intervals can occur in any relative order.
-/

@[expose] public section
namespace SFM.BaseField.Padding
open Finset Slab Interleave InternalPrice SampleGrid
open scoped Classical
noncomputable section

variable {α ι W : Type}
  (E : W → List ι) (u v : W → List ι) (l : List ι)

def ordered : W → W → Prop := fun i j => u i ++ E i <+: u j

def midpoint (w : W) := 2 * (u w).length + (E w).length

def separated : Prop := ∀ i j, i ≠ j →
  (u i).length + (E i).length ≤ (u j).length ∨
  (u j).length + (E j).length ≤ (u i).length

theorem before_of_midpoint
    (h : ∀ w, l = u w ++ E w ++ v w) (hs : separated E u)
    {i j : W} (hne : i ≠ j) (hle : midpoint E u i ≤ midpoint E u j) :
    ordered E u i j := by
  have ht := hs i j hne
  unfold midpoint at hle
  apply List.prefix_of_prefix_length_le (l₃ := l)
  · exact ⟨v i,(h i).symm⟩
  · exact ⟨E j ++ v j, (List.append_assoc _ _ _).symm.trans (h j).symm⟩
  · rw [List.length_append]
    omega

variable [Fintype W]

def sorted := (univ : Finset W).toList.mergeSort
  (fun i j => decide (midpoint E u i ≤ midpoint E u j))

theorem permutation : (sorted E u).Perm univ.toList := List.mergeSort_perm _ _

theorem sorted_pairwise (h : ∀ w, l = u w ++ E w ++ v w) (hs : separated E u) :
    (sorted E u).Pairwise (ordered E u) := by
  have hn := (permutation E u).nodup_iff.mpr (nodup_toList _)
  have hm := List.pairwise_mergeSort (le := fun i j => decide (midpoint E u i ≤ midpoint E u j))
    (by intro i j k hi hj; exact decide_eq_true ((of_decide_eq_true hi).trans (of_decide_eq_true hj)))
    (by intro i j; simpa using le_total (midpoint E u i) (midpoint E u j)) univ.toList
  have hi : (sorted E u).Pairwise (fun i j => midpoint E u i ≤ midpoint E u j) := by
    simpa only [sorted,decide_eq_true_eq] using hm
  exact (hn.and hi).imp fun hij => before_of_midpoint E u v l h hs hij.1 hij.2

end
end SFM.BaseField.Padding
