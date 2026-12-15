module

public import SFM.InternalPriceFilterPadding
public import SFM.BaseFieldBuild

/-!
# Occupied-position counts for a full parity family

Two physical windows with the same parity cannot contain the same
rounded value. This counts the sorting leaves by distinct positions,
including arbitrarily large groups of atoms at one tied value.
-/

@[expose] public section
namespace SFM.FilterPilot
open Finset BaseField BaseField.Windows
open scoped Classical
noncomputable section

variable {α ι σ W : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  (D : Slab.Layout α ι σ) {h : ℝ} {index : W → ℤ}

theorem position_count [Fintype W] (hp : Parity index) (hh : 0 < h) :
    (∑ w, (Runs.occupied D.q (block D h (index w))).card) ≤ (univ.image D.q).card := by
  let t := fun w => Runs.occupied D.q (block D h (index w))
  have hs : ((univ : Finset W) : Set W).PairwiseDisjoint t := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro a hi hj
    obtain ⟨u,hu,rfl⟩ := (Runs.mem_occupied D.q).mp hi
    obtain ⟨v,hv,he⟩ := (Runs.mem_occupied D.q).mp hj
    exact hij (hp.inj (unique_index hh (hp.fixed i j)
      ((mem_block D u).mp hu) (he ▸ (mem_block D v).mp hv)))
  change (∑ w, (t w).card) ≤ _
  rw [← card_biUnion hs]
  refine card_le_card ?_
  intro a ha
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp ha
  obtain ⟨u,_,rfl⟩ := (Runs.mem_occupied D.q).mp hw
  exact mem_image_of_mem _ (mem_univ _)

variable {B Z : Type} [Fintype B] [DecidableEq B] [Fintype Z]
  (S : Scene α ι B Z) (j : ℤ)

theorem positions_eq (h : ℝ)
    (hc : ∀ i ∈ block D h j, S.q (S.label i) = D.q i) :
    S.positions (block D h j) = (Runs.occupied D.q (block D h j)).card := by
  rw [Scene.positions,Runs.occupied,Runs.occupied]
  exact congrArg (fun l => l.toFinset.card)
    (List.map_congr_left (show ∀ i ∈ block D h j, (S.q ∘ S.label) i = D.q i from hc))

end
end SFM.FilterPilot
