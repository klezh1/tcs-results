module

public import SFM.FiniteMenuCatalogue
public import SFM.FiniteMenuPrimary
public import SFM.InternalPricePrograms
public import SFM.MeasuredSampleGuard

/-!
# Enlarging a list without changing any earlier measurements

These inclusion lemmas let a branch request only its own finite list
while the machine uses a single larger one. The terminal grid and signal
guards are never used to derive fresh coefficients.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

variable {Q : Type} {F G : Finset (Form Q)} {C D : Finset ℚ} {d e m N : ℕ}

theorem step_subset_of (hf : F ⊆ G) (hc : C ⊆ D) : step F C ⊆ step G D := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact step_subset _ _ (hf ha)
  obtain ⟨⟨x,y,u,v⟩,_,rfl⟩ := mem_image.mp ha
  exact mem_step (hf x.property) (hf y.property) (hc u.property) (hc v.property)

theorem expand_subset_of (hf : F ⊆ G) (hc : C ⊆ D) (hd : d ≤ e) :
    expand F C d ⊆ expand G D e := by
  refine Subset.trans ?_ (expand_mono G D hd)
  clear hd
  induction d with
  | zero => exact hf
  | succ _ ih => exact step_subset_of ih hc

theorem totals_subset_of (hf : F ⊆ G) (hm : m ≤ N) : totals F m ⊆ totals G N :=
  expand_subset_of (insert_subset_insert _ hf) (Subset.refl _) hm

theorem grid_subset_of (hf : F ⊆ G) (R m : ℕ) : grid F R m ⊆ grid G R m := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact subset_grid _ _ _ (hf ha)
  obtain ⟨⟨x,y,z⟩,_,rfl⟩ := mem_image.mp ha
  exact mem_union_right _ (mem_image.mpr
    ⟨(⟨x.val,hf x.property⟩,⟨y.val,hf y.property⟩,z),mem_univ _,rfl⟩)

theorem guard_subset_of (hf : F ⊆ G) :
    MeasuredSample.Guard.forms F ⊆ MeasuredSample.Guard.forms G := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact mem_union_left _ (hf ha)
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp ha
  exact mem_union_right _ (mem_image.mpr
    ⟨(⟨x.val,hf x.property⟩,⟨y.val,hf y.property⟩),mem_univ _,rfl⟩)

theorem absolute_subset_of {K : Type} [Fintype K] (hf : F ⊆ G)
    (hk : Fintype.card K ≤ N) (hu : -1 ∈ C) (hz : 0 ∈ C) :
    InternalPrice.absoluteMenu F K ⊆ totals (step G C) N := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact subset_totals _ _ (step_subset _ _ (hf ha))
  obtain ⟨y,_,hv⟩ := mem_biUnion.mp ha
  obtain ⟨v,_,he⟩ := mem_biUnion.mp hv
  refine masses_subset (f := fun i => absolute (y i).property v) ?_ hk he
  intro i
  exact step_subset_of hf (Subset.refl C) (absolute_mem (y i).property hu hz v)

theorem profile_subset_of [Fintype Q] (hk : d ≤ e) (hm : m ≤ N) :
    Repair.profileStock Q d m ⊆ Repair.profileStock Q e N := by
  apply totals_subset_of _ hm
  intro a ha
  obtain ⟨⟨q,r,s,t,i⟩,_,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨(q,r,s,t,⟨i.val,by omega⟩),mem_univ _,rfl⟩

theorem trial_weights_subset_of (hc : C ⊆ D) (hd : d ≤ e) :
    Trial.weights C d ⊆ Trial.weights D e := by
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact Trial.one _ _
  rcases mem_insert.mp ha with rfl | ha
  · exact Trial.neg _ _
  rcases mem_union.mp ha with ha|ha
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact Trial.power ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hd) _
  rcases mem_union.mp ha with ha|ha
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact Trial.dyad ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hd) _
  obtain ⟨⟨j,u⟩,hj,rfl⟩ := mem_image.mp ha
  obtain ⟨hj,hu⟩ := mem_product.mp hj
  exact Trial.divided ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hd) (hc hu)

theorem trial_subset_of (hf : F ⊆ G) (hc : C ⊆ D) (hd : d ≤ e) :
    Trial.menuForms F C d ⊆ Trial.menuForms G D e :=
  expand_subset_of hf (trial_weights_subset_of hc hd) le_rfl

end
end SFM.FiniteMenu
