module

public import SFM.RestrictionAuditSetupTables
public import SFM.PriceTransportLevel

/-!
# Finite catalogues for the concrete transport model

An installed level has a public finite description of its complete
measurement and of its success predicate. The bounds on coordinates,
mask indices and local carrier sizes are independent of the posterior.
-/

@[expose] public section
namespace SFM.RestrictionAudit
open Finset MeasuredSample PriceTransport Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    (A : Model α β γ ι Z) {n L R k : ℕ} {t : ℝ} {h : History β} {a : A.RecordAt n t}

theorem model_correct (ha : (A.rows n t).Stored L R k h a) :
    (fun f => (A.rows n t).Correct L f a) ∈
      Setup.bundles L R k (Fintype.card ι) β Model.targetOrder := by
  refine Setup.bundle_correct L R k (m := fun b => ((A.front n).atoms t b).card)
    (p := (A.rows n t).row) (S := (A.rows n t).names) (a := a)
    Model.targetOrder (fun _ _ => rfl) ?_ ha
  intro b _
  simpa only [Model.localType,Fintype.card_fin] using Fintype.card_le_of_embedding (A.embed n t b)

theorem model_level (E : Finset (α ↪ γ)) (P K J : ℕ)
    (he : A.priority ∈ E) (hp : A.top ≤ P)
    (hk : Fintype.card (Signs Z × Fin (2 * 2^n)) ≤ K)
    (ha : (A.rows n t).Stored L R k h a) :
    (A.amount n t a L J, A.mark n t a L J) ∈
      MarkStock.level E P K L R k J β ι Model.targetOrder := by
  have hpos : ∀ i, (A.after n).pos i ≤ P :=
    fun i => ((A.collapse n).live i).2.le.trans hp
  have hB := MarkStock.bundle_mem (Orders.restrict E ι) P K L R k J
    (m := fun b => ((A.front n).atoms t b).card)
    (A.after n) t (A.embed n t) A.images (A.rows n t).sub Model.targetOrder
    (fun b => MeasuredSample.Mesh.Bin.restrictRep (A.embed n t b) (A.rows n t).rep)
    (Orders.restrict_mem E he A.pick) hpos hk (A.rows n t).size (a := a) ha
  have hT := MarkStock.stage_mem E K he A.resolve (A.before n) t A.proj
    (A.after n) A.index (A.rows n t).rep hk
  exact MarkStock.plus_mem hB hT

end
end SFM.RestrictionAudit
