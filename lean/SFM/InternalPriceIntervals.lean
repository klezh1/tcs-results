module

public import SFM.InternalPriceIntervalFill

/-!
# Extending disjoint intervals to a decomposition of the whole order

The hypotheses are only the two endpoints of each interval, its actual
prefix and the pairwise absence of overlap. Empty intervals may be
placed at any cuts not strictly inside a nonempty interval.
-/

@[expose] public section
namespace SFM.BaseField.Padding
open Finset Slab Interleave InternalPrice SampleGrid
open scoped Classical
noncomputable section

variable {α ι W : Type}
  (E : W → List ι) (u v : W → List ι) (l : List ι)

variable [DecidableEq W] [DecidableEq α] [Fintype W] [Nonempty W]
  (A : ι → Finset α) (P : W → Finset α)

theorem exists_of_segments
    (h : ∀ w, l = u w ++ E w ++ v w)
    (hp : ∀ w, P w = cover A (u w))
    (hs : ∀ i j, i ≠ j →
      (u i).length + (E i).length ≤ (u j).length ∨
      (u j).length + (E j).length ≤ (u i).length) :
    Nonempty (Padding A E P l) := by
  have hn := (permutation E u).nodup_iff.mpr (nodup_toList _)
  have hall (w : W) : w ∈ sorted E u := (permutation E u).mem_iff.mpr (mem_toList.mpr (mem_univ w))
  have he : sorted E u ≠ [] := by
    obtain ⟨w⟩ := ‹Nonempty W›
    exact List.ne_nil_of_mem (hall w)
  obtain ⟨a,b,h₁,h₂⟩ := fill E u v l A h hn (sorted_pairwise E u v l h hs) he []
    (fun _ _ => List.nil_prefix)
  refine ⟨⟨sorted E u,hn,?_,a,b,?_,?_⟩⟩
  · ext w
    exact iff_of_true (List.mem_toFinset.mpr (hall w)) (mem_univ _)
  · simpa only [List.nil_append] using h₁
  · intro w
    rw [hp]
    simpa only [cover,empty_union] using h₂ w (hall w)

theorem exists_of_intervals (c : W → ℕ)
    (hle : ∀ w, c w + (E w).length ≤ l.length)
    (h : ∀ w, l = l.take (c w) ++ E w ++ l.drop (c w + (E w).length))
    (hp : ∀ w, P w = cover A (l.take (c w)))
    (hs : ∀ i j, i ≠ j →
      c i + (E i).length ≤ c j ∨ c j + (E j).length ≤ c i) :
    Nonempty (Padding A E P l) := by
  refine exists_of_segments E (fun w => l.take (c w))
    (fun w => l.drop (c w + (E w).length)) l A P h hp ?_
  intro i j hij
  have hh (w : W) : (l.take (c w)).length = c w :=
    (List.length_take).trans (min_eq_left ((Nat.le_add_right _ _).trans (hle w)))
  simp only [hh]
  exact hs i j hij

end
end SFM.BaseField.Padding
