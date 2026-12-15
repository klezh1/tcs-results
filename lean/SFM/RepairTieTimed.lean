module

public import SFM.RepairTieMixture
public import SFM.MeasuredSampleTimedLayer
public import SFM.PriceTransportTimedMarks

/-!
# Call and signal budgets for one whole tie correction
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ κ ι Z W : Type} [Fintype α] [Fintype β] [Fintype Z] [Fintype W]
    [DecidableEq α] [DecidableEq β] [LinearOrder γ] [LinearOrder κ]
    {s : Scores α (Signs Z)} {g : α → α} {v : Snapshot α Z}
    {θ : ℝ} {h : History β}
    {e : α ↪ γ} {proj : Finset α → Finset β} {w : W → ℕ}

omit [Fintype Z] in
theorem timed (hp : requests e g v proj ⊆ h.toFinset)
    (hs : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (d : α ↪ κ) (r : α → Option ι) :
    Timed h (8 * Mesh.depth α + 4) (Mesh.correctionBits α)
      (discrete β (Bucket.Mark ι)) (PriceTransport.Marks.project r (sample e g v proj d)) :=
  PriceTransport.Marks.timed_project r
    ((Mesh.corrected_timed _ e d (List.Subset.refl _)).project_discrete
      (mapped hp) (fun f hf => submodular _ _ _ (hs f hf)))

theorem mix_timed (hp : ∀ i, requests e g (live s θ (w i)) proj ⊆ h.toFinset)
    (hs : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (d : α ↪ κ) (o : α → Option ι) (r : ι → Option ι) :
    Timed h (8 * Mesh.depth α + 4) (Mesh.correctionBits α + Fintype.card W)
      (discrete β (Bucket.Mark ι)) (mix e g s θ proj w d o r) := by
  rw [← card_univ]
  exact PriceTransport.Marks.timed (fun i _ => weight_paid hp i)
    (fun f hf i _ => weight_nn hs e g s θ w f hf i)
    (fun i _ => timed (hp i) hs d _)

end
end SFM.Repair.Tie
