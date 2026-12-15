module

public import SFM.BaseFieldChartMirror
public import SFM.FiniteMenuScene

/-!
# Prices from a reused ordinal chart

The two calibrated readings depend only on the local table and on
the phases of anchors that occur in the installed word.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField
open scoped Classical
noncomputable section

namespace Mirror
variable {m : ℕ} {α ι γ Z : Type} [DecidableEq α] [Fintype γ] [DecidableEq γ]
    [Fintype Z] [Nonempty Z]
    {L : Port (Fin m) α ι} {R : Scene (Fin m) (Fin m) (Fin m) Z} {S : Scene α ι γ Z}
    (M : Mirror L R S)
    {u : List ι} (hu : (List.finRange m).map L.e = u)
    (hl : R.label = id) (hs : S.Stock) (ho : S.Ordered u)
    (f : Finset α → ℝ) (τ : Instruction α ι → ℝ)

theorem install_M :
    (M.install hu hl hs ho).M f L.pre τ =
      (M.chart hu hl hs ho).choose.M (f ∘ L.side) ∅ (stored τ ∘ L.push) := by
  subst u
  exact M.M_eq _ _ _

theorem install_L :
    (M.install hu hl hs ho).L f τ =
      (M.chart hu hl hs ho).choose.L (f ∘ L.side) (stored τ ∘ L.push) := by
  subst u
  exact M.L_eq _ _ _

end Mirror

namespace Chart
variable {Z : Type} [Fintype Z] [Nonempty Z]

theorem price_eq (C D : Chart Z) (h : C = D)
    (f : Finset (Fin C.size) → ℝ) (g : Finset (Fin D.size) → ℝ)
    (τ : Instruction (Fin C.size) (Fin C.size) → ℝ)
    (τ' : Instruction (Fin D.size) (Fin D.size) → ℝ)
    (hf : ∀ U, f U = g (U.map (finCongr (congrArg size h)).toEmbedding))
    (ht : ∀ I ∈ C.choose.acts, ∀ I' : Instruction (Fin D.size) (Fin D.size),
      HEq I I' → τ I = τ' I') :
    C.choose.M f ∅ τ = D.choose.M g ∅ τ' ∧ C.choose.L f τ = D.choose.L g τ' := by
  subst D
  have he : f = g := by
    funext U
    simpa only [finCongr_refl,Equiv.refl_toEmbedding,map_refl] using hf U
  subst g
  have ha (a : List (Instruction (Fin C.size) (Fin C.size))) (hs : a ⊆ C.choose.acts) :
      BaseField.measuredBill C.scene.atom f τ a = BaseField.measuredBill C.scene.atom f τ' a := by
    apply congrArg List.sum
    refine List.map_congr_left fun I hi => ?_
    exact congrArg (I.cost C.scene.atom f) (ht I (hs hi) I HEq.rfl)
  refine ⟨?_,ha _ (List.Subset.refl _)⟩
  rw [Scene.Design.M,Scene.Design.M,← measuredBill_anchor,← measuredBill_anchor,
    ha (C.choose.collection.map Instruction.anchor) C.choose.collect_subset]

theorem price_heq (C D : Chart Z) (h : C = D)
    (f : Finset (Fin C.size) → ℝ) (g : Finset (Fin D.size) → ℝ)
    (τ : Instruction (Fin C.size) (Fin C.size) → ℝ)
    (τ' : Instruction (Fin D.size) (Fin D.size) → ℝ)
    (hf : ∀ U, f U = g (U.map (finCongr (congrArg size h)).toEmbedding))
    (ht : HEq τ τ') :
    C.choose.M f ∅ τ = D.choose.M g ∅ τ' ∧ C.choose.L f τ = D.choose.L g τ' := by
  subst D
  apply C.price_eq C rfl f g τ τ' hf
  intro I _ I' hI
  rw [eq_of_heq ht,eq_of_heq hI]

end Chart
end
end SFM.Repair.Port
