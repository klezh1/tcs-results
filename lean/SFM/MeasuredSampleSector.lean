module

public import SFM.MeasuredSampleQuotient
public import SFM.PriceTransportPaired

/-!
# Stable count groups and their residual budgets

A group of equal counts is evaluated with the full higher-count prefix
already included. It keeps the original ground type, with elements
outside the group contributing no marginal. Every cut cost in this
minor is charged to the original mask residuals.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset SignBase Greedy CountSort Widths Competitor
open scoped Classical
noncomputable section

variable {ι β κ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder β]
    (s : ι ↪ β) (k : ι → ℕ) (c : ℕ) {f : Table ι}

def level : Finset ι := univ.filter fun i => k i = c

omit [DecidableEq ι] in
@[simp] theorem mem_level (i : ι) : i ∈ level k c ↔ k i = c := by simp [level]

def slice (S : Finset ι) := (S ∩ top k c) ∪ top k (c+1)

theorem slice_eq (S : Finset ι) :
    slice k c S = (S ∩ level k c) ∪ top k (c+1) := by
  ext i
  simp only [slice, mem_union, mem_top, mem_inter, mem_level]
  by_cases hi : i ∈ S <;> simp only [hi, true_and, false_and, false_or]
  omega

def sector (f : Table ι) : Table ι := fun S => f (slice k c S) - f (top k (c+1))

theorem sector_empty (f : Table ι) : sector k c f ∅ = 0 := by simp [sector, slice]

theorem sector_submodular (hf : IsSubmodular f) : IsSubmodular (sector k c f) := by
  intro S T
  have h₁ : slice k c (S ∪ T) = slice k c S ∪ slice k c T := by
    ext i
    simp only [slice, mem_union, mem_inter]
    tauto
  have h₂ : slice k c (S ∩ T) = slice k c S ∩ slice k c T := by
    ext i
    simp only [slice, mem_union, mem_inter]
    tauto
  unfold sector
  rw [h₁, h₂]
  linarith only [hf (slice k c S) (slice k c T)]

theorem sector_price (f : Table ι) (i : ι) :
    greedyOn s (sector k c f) univ i =
      if k i = c then greedyOn (sorted s k) f univ i else 0 := by
  change sector k c f (insert i (prior s i)) - sector k c f (prior s i) = _
  by_cases hi : k i = c
  · subst c
    rw [ite_eq_left rfl, sorted_price, sector, sector, sub_sub_sub_cancel_right]
    rw [slice, slice, insert_inter_of_mem (by simp : i ∈ top k (k i)), insert_union]
  · have hn : i ∉ level k c := (mem_level _ _ _).not.mpr hi
    rw [ite_eq_right hi, sector, sector, slice_eq, slice_eq, insert_inter_of_notMem hn, sub_self]

theorem sector_residual (he : f ∅ = 0) (S : Finset ι) :
    residual (sector k c f) (greedyOn s (sector k c f) univ) S =
      residual f (greedyOn (sorted s k) f univ) (slice k c S) := by
  have hd : Disjoint (S ∩ level k c) (top k (c+1)) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have h₁ := (mem_level _ _ _).mp (mem_inter.mp hi).2
    have h₂ := (mem_top _ _ _).mp hj
    omega
  have hm : S.filter (fun i => k i = c) = S ∩ level k c := by ext; simp
  simp only [Widths.residual, sector_price, ← sum_filter, hm, slice_eq, sum_union hd, tight s k he]
  rw [sector, slice_eq]
  ring

theorem sector_bound (hf : IsSubmodular f) (he : f ∅ = 0) (S : Finset ι) :
    residual (sector k c f) (greedyOn s (sector k c f) univ) S ≤
      residual f (greedyOn (sorted s k) f univ) S := by
  let y := greedyOn (sorted s k) f univ
  have hy := isBase_greedyOn (sorted s k) hf he
  have hz (a : ℕ) : residual f y (top k a) = 0 := by
    rw [Widths.residual, tight s k he a, sub_self]
  have h₀ := submodular_residual hf y S (top k c)
  have h₁ := submodular_residual hf y (S ∩ top k c) (top k (c+1))
  have h₂ := residual_nonneg hy (S ∪ top k c)
  have h₃ := residual_nonneg hy (S ∩ top k c ∩ top k (c+1))
  rw [sector_residual s k c he, slice]
  unfold y at *
  linarith only [h₀, h₁, h₂, h₃, hz c, hz (c+1)]

variable [Fintype κ] (M : κ → Finset ι)

theorem energy_sorted (hf : IsSubmodular f) (he : f ∅ = 0) :
    energy M f (greedyOn (sorted s (count M)) f univ) ≤ energy M f (greedyOn s f univ) := by
  rw [energy_eq, energy_eq]
  apply sub_le_sub_left
  rw [← threshold_sum, ← threshold_sum]
  exact sum_le_sum fun _ _ => (isBase_greedyOn s hf he).1 _ |>.trans
    (tight s (count M) he _).symm.le

theorem sorted_distance (hf : IsSubmodular f) (he : f ∅ = 0) :
    CountSort.dist f (sorted s (count M)) s ≤ 2 * energy M f (greedyOn s f univ) := by
  let y := greedyOn s f univ
  let key := count M
  let C := univ.image key
  have hc (i : ι) : key i ∈ C := mem_image_of_mem _ (mem_univ i)
  have hsum (c : ℕ) : ∑ i, (jump (left f y key c) s i + jump (right f y key c) s i) =
      left f y key c univ + right f y key c univ := by
    rw [sum_add_distrib, jump_sum _ _ _ (fun _ _ _ _ => mem_univ _),
      jump_sum _ _ _ (fun _ _ _ _ => mem_univ _),
      (initial he y key c).1, (initial he y key c).2, sub_zero, sub_zero]
  calc
    _ ≤ ∑ i, ∑ c ∈ C, (jump (left f y key c) s i + jump (right f y key c) s i) := by
      unfold CountSort.dist
      refine sum_le_sum fun i _ => ?_
      rw [← CountSort.change hf s key C hc i]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
      have ha := increments hf s key c i
      exact (abs_sub _ _).trans (le_of_eq (by rw [abs_of_nonneg ha.1, abs_of_nonneg ha.2.1]))
    _ ≤ _ := by
      rw [sum_comm]
      simp_rw [hsum]
      exact occupied_cost M s hf he

end
end SFM.MeasuredSample.Mesh
