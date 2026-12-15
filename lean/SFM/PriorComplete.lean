module

public import SFM.PriorCommonComplete
public import SFM.FiniteMenuEndpoint

/-!
# Closure of the finite-prior argument

The two receipts kept for each stored phase witness the recurring
archive. No trace or strategy is an input to the resulting theorem.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open LiveProgress.Reset.Projection
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  (G : Grid s n) (π : Input n ι) (M : FiniteMenu.Global n) (h : Large s n)

theorem sparse_maintenance (hM : M.Ready) :
    (sideBook G π M h (jointShift (fun i => (π.sample i).val) h)).Operates := by
  intro T C t u hu b g E f K L R hist
  constructor
  · exact fun ha _ => R.quiet_book h _ hist ha
  · intro _ l hf r D B
    obtain ⟨X⟩ := R.split_rows h _ hist
    exact B.sparse_plan X hM

theorem sufficient (D : FiniteMenu.Padding.Size n) (hd : D.Large) :
    Sufficient D := by
  apply sufficient_of_strip D hd
  intro G ι _ π
  exact ⟨_,sparse_maintenance G π _ hd (FiniteMenu.Global.ready _)⟩

end
end SFM.Prior.Control
