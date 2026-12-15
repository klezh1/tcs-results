module

public import SFM.FilterPilotEnergy
public import SFM.LiveProgressRemap

/-!
# Equality of profile prices under a local renaming

Every term in the pilot invoice is evaluated on the local minor.
The order of the labels is irrelevant once the local scan vector
has been computed.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField Widths Folds
open scoped Classical
noncomputable section

variable {α β Z : Type} (e : α ≃ β) {f : Finset α → ℝ} {f' : Finset β → ℝ}
  {q g φ : α → ℝ} {q' g' φ' : β → ℝ} {z : Z → α → ℝ} {z' : Z → β → ℝ}
  (hf : ∀ U, f U = f' (U.map e.toEmbedding))
  (hg : ∀ i, g i = g' (e i)) (hq : ∀ i, q i = q' (e i))
  (hφ : ∀ i, φ i = φ' (e i)) (hz : ∀ w i, z w i = z' w (e i))

include hf hg in
theorem residual_eq (U : Finset α) :
    Widths.residual f g U = Widths.residual f' g' (U.map e.toEmbedding) := by
  rw [Widths.residual,Widths.residual,hf,Finset.sum_map]
  exact congrArg (f' (U.map e.toEmbedding) - ·) (sum_congr rfl fun i _ => hg i)

variable [Fintype α] [Fintype β]

include hq in
theorem upper_eq (a : ℝ) :
    (upperSet q a).map e.toEmbedding = upperSet q' a := by
  ext x
  obtain ⟨i,rfl⟩ := e.surjective x
  change e.toEmbedding i ∈ _ ↔ _
  rw [mem_map',mem_upperSet,mem_upperSet,hq]

include hq hφ in
theorem masks_eq (a : ℝ) :
    (upperSet (q + φ) a).map e.toEmbedding = upperSet (q' + φ') a ∧
    (upperSet (q - φ) a).map e.toEmbedding = upperSet (q' - φ') a :=
  ⟨upper_eq e (fun i => congrArg₂ (· + ·) (hq i) (hφ i)) a,
    upper_eq e (fun i => congrArg₂ (· - ·) (hq i) (hφ i)) a⟩

include hf hg hq hφ in
theorem energy_eq (a : ℝ) : Folds.energy f g q φ a = Folds.energy f' g' q' φ' a := by
  rw [Folds.energy,Folds.energy,residual_eq e hf hg,residual_eq e hf hg,
    (masks_eq e hq hφ a).1,(masks_eq e hq hφ a).2]

include hf hq hφ in
theorem profile_eq [DecidableEq α] [DecidableEq β] (a : ℝ) :
    Folds.profile f q φ a = Folds.profile f' q' φ' a := by
  simp only [Folds.profile,Folds.gap,hf,map_union,map_inter,
    (masks_eq e hq hφ a).1,(masks_eq e hq hφ a).2]

variable [Fintype Z]

include hf hg hq hz in
theorem slot_eq (N : ℕ) (b u : ℝ) :
    CountSort.energy (Slots.masks N b u q z) f g =
    CountSort.energy (Slots.masks N b u q' z') f' g' := by
  refine sum_congr rfl fun w _ => ?_
  have h : ∀ i, Slots.score q z w.1 i = Slots.score q' z' w.1 (e i) := by
    intro i
    simp only [Slots.score]
    split <;> simp only [Pi.add_apply,Pi.sub_apply,hq,hz]
  rw [residual_eq e hf hg,Slots.masks,Slots.masks,upper_eq e h]

include hf hg hq hφ hz in
theorem invoice_eq [DecidableEq α] [DecidableEq β] (N : ℕ) (a δ u h J : ℝ)
    {m : ℕ} (t : ℝ × Fin m) :
    FilterPilot.value f g q φ z N a δ u h J t =
    FilterPilot.value f' g' q' φ' z' N a δ u h J t := by
  rw [FilterPilot.value,FilterPilot.value,energy_eq e hf hg hq hφ,
    slot_eq e hf hg hq hz,profile_eq e hf hq hφ]

end
end SFM.Repair.Port
