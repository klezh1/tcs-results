module

public import SFM.RestrictionAuditMarkStock
public import SFM.RepairTie

/-!
# Finite marks for an exact tie

The snapshot, signs and sorted counts are allowed to have arbitrarily
large types. They influence the sampler only through three finite maps
and the two priority orderings.
-/

@[expose] public section
namespace SFM.RestrictionAudit.MarkStock
open Finset MeasuredSample PriceTransport Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ δ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [LinearOrder γ] [LinearOrder δ]

def tie (β ι : Type) [Fintype β] [Fintype ι] (E : Finset (α ↪ γ))
    (T : Finset (α ↪ δ)) : Finset (MarkAtom β ι) :=
  univ.image fun z : ↥E × ↥T × (Finset α → Finset β) × (α → Option α) × (α → Option ι) =>
    let w := z.2.2
    let table := FiniteMenu.localTable w.1 (some (w.1 ∅))
    (fun f => 2 * MeasuredSample.Mesh.charge w.2.1 z.1.val (table f),
      Marks.project w.2.2 (fun f =>
        MeasuredSample.Mesh.corrected w.2.1 z.1.val z.2.1.val (table f)))

theorem tie_mem {E : Finset (α ↪ γ)} {T : Finset (α ↪ δ)} {e : α ↪ γ} {t : α ↪ δ}
    (he : e ∈ E) (ht : t ∈ T) (g : α → α) (v : Snapshot α Z)
    (proj : Finset α → Finset β) (r : α → Option ι) :
    (fun f => 2 * Repair.Tie.price e g v proj f,
      Marks.project r (Repair.Tie.sample e g v proj t)) ∈ tie β ι E T := by
  exact mem_image.mpr ⟨(⟨e,he⟩,⟨t,ht⟩,Repair.Tie.address g v proj,Repair.Tie.proxy e v,r),
    mem_univ _,rfl⟩

end
end SFM.RestrictionAudit.MarkStock
