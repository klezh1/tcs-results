module

public import SFM.PressureAssembly

/-!
# Explicit law of a tagged four-corner cell

The full record may include additional comparisons and coin outcomes.
Its projection onto a single cell retains both strict prefixes. Here the
grid sum is written as a sum over the actual row and column identifiers.
-/

@[expose] public section
namespace SFM.LiveProgress

open Finset Interleave SampleGrid PressureAssembly
noncomputable section

variable {α ι W : Type*} [DecidableEq α] [DecidableEq ι]

section Grid

variable (A : ι → Finset α)

theorem indexed_scan (F : Finset α → ι → ℝ) (P : Finset α)
    {u : List ι} (hu : u.Nodup) :
    scan A F P u = ∑ i ∈ u.toFinset, F (P ∪ before A u i) i := by
  induction u generalizing P with
  | nil => simp [scan]
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.nodup_cons.mp hu
    rw [List.toFinset_cons, sum_insert (by simpa), scan, ih _ hu]
    apply congrArg₂ (· + ·)
    · simp [before]
    refine sum_congr rfl fun j hj => ?_
    have he : i ≠ j := fun eq => hi (eq.symm ▸ List.mem_toFinset.mp hj)
    simp only [before, ite_eq_right he, union_assoc]

theorem indexed_grid (H : Finset α → ι → ι → ℝ) (P : Finset α)
    {u v : List ι} (hu : u.Nodup) (hv : v.Nodup) :
    grid A H P u v = ∑ i ∈ u.toFinset, ∑ j ∈ v.toFinset,
      H (P ∪ before A u i ∪ before A v j) i j := by
  rw [grid, indexed_scan _ _ _ hu]
  exact sum_congr rfl fun _ _ => indexed_scan _ _ _ hv

def tagged (k : W) (P : Finset α) (u v : List ι) (i j : ι) : Cell α ι W :=
  ⟨k, P ∪ before A u i ∪ before A v j, i, j⟩

def weight (f : Finset α → ℝ) (P : Finset α) (u v : List ι) (i j : ι) :=
  cell A f (P ∪ before A u i ∪ before A v j) i j

theorem weight_total (f : Finset α → ℝ) (P : Finset α)
    {u v : List ι} (hu : u.Nodup) (hv : v.Nodup) :
    ∑ i ∈ u.toFinset, ∑ j ∈ v.toFinset, weight A f P u v i j =
      mass f P (cover A u) (cover A v) :=
  (indexed_grid A _ P hu hv).symm.trans (grid_mass A f P u v)

theorem weight_nn {f : Finset α → ℝ} (hf : IsSubmodular f) (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v)) {i j : ι}
    (hi : i ∈ u.toFinset) (hj : j ∈ v.toFinset) : 0 ≤ weight A f P u v i j :=
  cell_nonneg A hf hd _ (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)

theorem cells_law {f : Finset α → ℝ} (hf : IsSubmodular f) (k : W) (P : Finset α)
    {u v : List ι} (hu : u.Nodup) (hv : v.Nodup) (hd : Disjoint (cover A u) (cover A v))
    (g : Cell α ι W → ℝ) :
    mass f P (cover A u) (cover A v) *
      Program.mean f (readCell k A P u v g) (sample A P u v) =
      ∑ i ∈ u.toFinset, ∑ j ∈ v.toFinset, weight A f P u v i j * g (tagged A k P u v i j) := by
  rw [sample_scaled _ _ hf _ hd, indexed_grid _ _ _ hu hv]
  rfl

end Grid

end
end SFM.LiveProgress
