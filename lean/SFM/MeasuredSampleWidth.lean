module

public import SFM.MeasuredSampleSector

/-!
# Width of active signature quotients

On a fixed count group, extend each membership mask to unused labels by
copying one member of that group. All extended counts are equal. This
makes the constant-count width estimate available on the unchanged
ground type, with residual charged to the original masks.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset SignBase CountSort Widths Competitor
open scoped Classical
noncomputable section

variable {ι β κ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder β]
    (s : ι ↪ β) (k : ι → ℕ) (c : ℕ) {f : Table ι}

def copy (j i : ι) := if k i = c then i else j

def copied (j : ι) (A : Finset ι) := univ.filter fun i => copy k c j i ∈ A

@[simp] theorem mem_copied (j i : ι) (A : Finset ι) :
    i ∈ copied k c j A ↔ copy k c j i ∈ A := by simp [copied]

theorem slice_copied (j : ι) (A : Finset ι) : slice k c (copied k c j A) = slice k c A := by
  rw [slice_eq, slice_eq]
  congr 1
  ext i
  by_cases hi : k i = c <;> simp [copy, hi]

theorem copy_compl (j : ι) (A : Finset ι) : (copied k c j A)ᶜ = copied k c j Aᶜ := by
  ext i
  simp

theorem width_copied (j : ι) (A : Finset ι) (f : Table ι) :
    cutWidth (sector k c f) (copied k c j A) = cutWidth (sector k c f) A := by
  simp only [cutWidth, sector, copy_compl, slice_copied]

variable [Fintype κ] (M : κ → Finset ι)

def copiedMasks (c : ℕ) (j : ι) (m : κ) := copied (count M) c j (M m)

omit [Fintype ι] in
theorem copy_count {j : ι} (hj : count M j = c) (i : ι) :
    count M (copy (count M) c j i) = c := by
  unfold copy
  split
  · assumption
  · exact hj

theorem copied_count {j : ι} (hj : count M j = c) (i : ι) :
    count (copiedMasks M c j) i = c := by
  have he : count (copiedMasks M c j) i = count M (copy (count M) c j i) := by
    simp only [count, copiedMasks, mem_copied]
  exact he.trans (copy_count c M hj i)

/-- It suffices for the projected label to be constant within a
signature of the selected count group. -/
def Respects (r : ι → Option ι) :=
  ∀ i j, (∀ m, i ∈ M m ↔ j ∈ M m) → r i = r j

theorem copied_cut (j : ι) {r : ι → Option ι} (hr : Respects M r)
    (A : Finset (Option ι)) :
    TileCut (copiedMasks M c j) (copied (count M) c j (fiber r A)) := by
  intro i a hi
  simp only [copiedMasks, mem_copied] at hi
  rw [mem_copied, mem_copied, fiber_mem, fiber_mem, hr _ _ hi]

theorem copied_energy (j : ι) (hf : IsSubmodular f) (he : f ∅ = 0) :
    let g := sector (count M) c f
    energy (copiedMasks M c j) g (greedyOn s g univ) ≤ energy M f (greedyOn s f univ) := by
  refine le_trans ?_ (energy_sorted s M hf he)
  refine sum_le_sum fun m _ => ?_
  unfold copiedMasks
  rw [sector_residual _ _ _ he, slice_copied, ← sector_residual _ _ _ he]
  exact sector_bound s (count M) c hf he (M m)

theorem collapse_width (r : ι → Option ι) (f : Table ι) (S : Finset (Option ι)) :
    cutWidth (collapse r f) S = cutWidth f (fiber r S) := by
  simp only [cutWidth, collapse, fiber_empty, fiber_full, fiber_compl]

def logFactor (ι : Type) [Fintype ι] : ℝ := (Nat.clog 2 (Fintype.card ι ^ 2) : ℝ) + 1

theorem width_sector {r : ι → Option ι} (hr : Respects M r)
    (hc : c ∈ univ.image (count M)) (hf : IsSubmodular f) (he : f ∅ = 0) :
    Bucket.maxWidth (collapse r (sector (count M) c f)) ≤
      4 * energy M f (greedyOn s f univ) * logFactor ι := by
  obtain ⟨j, _, hj⟩ := mem_image.mp hc
  let g := sector (count M) c f
  have hg := sector_submodular (count M) c hf
  have hg₀ := sector_empty (count M) c f
  have hy := isBase_greedyOn s hg hg₀
  obtain ⟨S,hS⟩ := Bucket.maxWidth_attained (collapse r g)
  rw [← hS, collapse_width, ← width_copied _ _ j, cutWidth, hg₀, sub_zero]
  refine (width_bound (copiedMasks M c j) hg hg₀
    (fun i a => (copied_count c M hj i).trans (copied_count c M hj a).symm)
    hy _ (copied_cut c M j hr S)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (copied_energy s c M j hf he) (by norm_num))
    (by positivity)

end
end SFM.MeasuredSample.Mesh
