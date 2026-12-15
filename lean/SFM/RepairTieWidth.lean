module

public import SFM.RepairTieSlice

/-!
# Removing the dummy exterior from the tie energy

The table on birth labels factors through a slice at a physical site.
Taking that slice with the ordinary real-valued center recovers the
exact tie minor used by the common-shift expectation bound.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores Competitor LiveProgress Ties
open scoped Classical
noncomputable section

variable {ι Z : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) {δ : ℝ} (hδ : 0 < δ) (b : ℕ) (F : Table ι)

def tick (δ : ℝ) (b : ℕ) := (b:ℝ) * δ

abbrev row (p : ι → ℕ) (δ : ℝ) (b : ℕ) := Block (center δ p) (tick δ b)

def select (p : ι → ℕ) (δ : ℝ) (b : ℕ) (U : Finset ι) :=
  univ.filter fun i : row p δ b => i.val ∈ U

omit [Fintype ι] [DecidableEq ι] in
theorem center_iff (hδ : 0 < δ) (i : ι) :
    center δ p i = tick δ b ↔ p i = b := by
  simp only [center, tick, mul_left_inj' hδ.ne', Nat.cast_inj]

include hδ

theorem slice_eq (U : Finset ι) :
    slice p b U = Folds.above (center δ p) (tick δ b) ∪
      (select p δ b U).map (labels (center δ p) (tick δ b)) := by
  ext i
  simp only [slice, select, mem_filter, mem_univ, true_and, mem_union, Folds.mem_above,
    mem_map, labels, Function.Embedding.coe_subtype]
  have he : tick δ b < center δ p i ↔ b < p i := by
    rw [tick, center, mul_lt_mul_iff_left₀ hδ, Nat.cast_lt]
  rw [he]
  refine or_congr_right ⟨fun h => ⟨⟨i,(center_iff p b hδ i).mpr h.1⟩, h.2,rfl⟩, ?_⟩
  rintro ⟨j, hj, rfl⟩
  exact ⟨(center_iff p b hδ j.val).mp j.property,hj⟩

def onRow (p : ι → ℕ) (δ : ℝ) (b : ℕ) (F : Table ι) :=
  SignBase.minor (labels (center δ p) (tick δ b)) F (Folds.above (center δ p) (tick δ b))

theorem part_eq (U : Finset ι) : part p b F U = onRow p δ b F (select p δ b U) := by
  simp only [part, slice_eq p hδ, onRow, SignBase.minor]
  have he : select p δ b ∅ = ∅ := by simp [select]
  rw [he, map_empty, union_empty]

theorem part_cut (U : Finset ι) :
    cutWidth (part p b F) U = cutWidth (onRow p δ b F) (select p δ b U) := by
  have he : select p δ b Uᶜ = (select p δ b U)ᶜ := by ext; simp [select]
  have h₀ : select p δ b ∅ = ∅ := by simp [select]
  have h₁ : select p δ b univ = univ := by simp [select]
  simp only [cutWidth, part_eq p hδ, he, h₀, h₁]

omit hδ in
theorem select_mask (z : Z → ι → ℝ) (θ : ℝ) (n : ℕ) (a : Signs Z × Fin (2 * 2^n)) :
    select p δ b ((ordered (2^n) δ p z).masks θ a) =
      PriceTransport.Mesh.allMasks (restricted (center δ p) z (tick δ b)) n θ a := by
  ext i
  simp only [select, mem_filter, mem_univ, true_and, masks, PriceTransport.Mesh.allMasks,
    PriceTransport.Mesh.mem_masks, PriceTransport.Mesh.normScore, ordered,
    PriceTransport.Mesh.normalize, Pi.smul_apply, Ties.value]

end
end SFM.Repair.Tie
