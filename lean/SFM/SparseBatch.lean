module
public import SFM.BaseFieldSignature
public import SFM.RepairLattice

/-!
# One batch of signed grid masks

The grid and shift come from public lattice data. A single common
shift suffices for all fields in a batch. Each shift has an actual
slot range, and the mean charge of those masks is controlled by the
sum of local centered widths.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Widths Folds Repair
noncomputable section

variable {α Z : Type} {m N : ℕ} {a δ u o : ℝ} {q : α → ℝ} {z : Z → α → ℝ}

structure Batch (m N : ℕ) (a δ u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) : Prop where
  phases : 0 < m
  tick : 0 < δ
  pitch : u = (m:ℝ) * δ
  scores : ∀ i v, a ≤ Slots.score q z v i ∧ Slots.score q z v i ≤ a + (N:ℝ)*u
  grids : ∃ R, Mesh R a δ (N*m) ∧ ∀ k, Folds.Grid R q (z k)

namespace Batch

variable (B : Batch m N a δ u q z)
include B

theorem positive : 0 < u := B.pitch.symm ▸ mul_pos (Nat.cast_pos.mpr B.phases) B.tick

theorem tracks (j : Fin m) : Tracks N a (first a δ j) u q z :=
  ⟨B.positive,(first_range B.tick.le B.pitch a j).1,
    (first_range B.tick.le B.pitch a j).2,B.scores⟩

theorem restrict {β : Type} (e : β → α) : Batch m N a δ u (q ∘ e) (fun k => z k ∘ e) := by
  obtain ⟨R,hR,hg⟩ := B.grids
  refine ⟨B.phases,B.tick,B.pitch,?_,R,hR,fun k =>
    ⟨(hg k).nonempty,fun i => (hg k).plus (e i),fun i => (hg k).minus (e i)⟩⟩
  intro i v
  obtain ⟨k,b⟩ := v
  cases b
  · exact B.scores (e i) (k,false)
  · exact B.scores (e i) (k,true)

variable [Fintype α] [Fintype Z]

omit B in
theorem of_lattice (hm : 0 < m) (hδ : 0 < δ) (hu : u = (m:ℝ) * δ)
    (ha : aligned o δ a) (hq : ∀ i, aligned o δ (q i)) (hz : ∀ k i, aligned 0 δ (z k i))
    (scores : ∀ i v, a ≤ Slots.score q z v i ∧ Slots.score q z v i ≤ a + (N:ℝ)*u) :
    Batch m N a δ u q z := by
  obtain ⟨R,hR,hg,_⟩ := common_mesh q z hδ ha (N*m) hq hz
  exact ⟨hm,hδ,hu,scores,R,hR,hg⟩

variable {f : Finset α → ℝ} {g : α → ℝ}

theorem nonneg (hg : IsBase f g) (j : Fin m) :
    0 ≤ u * CountSort.energy (masks N (first a δ j) u q z) f g :=
  mul_nonneg B.positive.le (sum_nonneg fun _ _ => residual_nonneg hg _)

variable [DecidableEq α]

theorem mean (he : f ∅ = 0) (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i) :
    (shifts B.phases).mean
      (fun j => u * CountSort.energy (masks N (first a δ j) u q z) f g) ≤
      ∑ k, centeredWidth f q (z k) := by
  obtain ⟨R,hR,hgri⟩ := B.grids
  have hδ : δ = u / (m:ℝ) := by
    rw [B.pitch,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr B.phases).ne']
  have hm := grid_mean he hg hq B.phases z hgri (mesh_average hR hδ)
    (fun _ => Slots.phase a δ B.phases)
  have heq := mask_energy B.phases hR B.pitch f g q z
  rw [funext heq] at hm
  exact hm

end Batch
end
end SFM.Sparse
