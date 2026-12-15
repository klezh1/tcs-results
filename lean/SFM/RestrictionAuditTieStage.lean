module

public import SFM.RestrictionAuditOrders
public import SFM.RestrictionAuditTieStock
public import SFM.RepairTieStage

/-!
# Catalogue of the exact tie stage at an arbitrary real phase

Only the number of live labels bounds the mixture length. The primary
source priority stays unchanged. The target priority sorts the same
source by a count bounded by the number of masks.
-/

@[expose] public section
namespace SFM.RestrictionAudit.MarkStock
open Finset MeasuredSample Repair.Phases Repair.Phases.Scores Repair.Tie
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq ι] [LinearOrder γ]
    (E : Finset (α ↪ γ)) (K : ℕ)

theorem stage_mem {e : α ↪ γ} (he : e ∈ E) (g : α → α)
    (s : Scores α (Signs Z)) (θ : ℝ) (proj : Finset α → Finset β)
    (τ : Scores ι (Signs Z)) (o : α → Option ι) (r : ι → Option ι)
    (hK : Fintype.card (Signs Z × Fin (2 * τ.K)) ≤ K) :
    (capAt e g s θ proj τ.pos, correction e g s θ proj τ o r) ∈
      MarkStock.mix (tie β ι E (Orders.sort E K)) (Fintype.card ι) := by
  have ht : target e o (CountSort.count (τ.masks θ)) ∈ Orders.sort E K :=
    Orders.lift_mem E K he (fun i => (CountSort.count_bound _ i).trans hK) o
  have hs : (univ : Finset (Occupied τ.pos)).card ≤ Fintype.card ι := by
    rw [card_univ]
    change Fintype.card ↥(univ.image τ.pos) ≤ _
    rw [Fintype.card_coe]
    exact card_image_le.trans (le_of_eq card_univ)
  exact mix_mem _ _ (M := weight e g s θ proj (site τ.pos))
    (v := fun i => draw s θ (site τ.pos i) e (target e o (CountSort.count (τ.masks θ)))
      g o r proj) hs (fun i _ => tie_mem he ht g (live s θ (site τ.pos i)) proj (send o r))

end
end SFM.RestrictionAudit.MarkStock
