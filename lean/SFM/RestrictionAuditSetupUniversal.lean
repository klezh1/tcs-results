module

public import SFM.RestrictionAuditSetupSeries
public import SFM.RestrictionAuditSetupOffer

/-!
# A single setup stock for all live quotients

At dimension s the active labels are a subtype of the subsets of
Fin s. Taking the union over all such subtypes also covers those
selected after prior-dependent movements. No reindexing of calibrated
code vectors is necessary, since a stamp is already on the common
physical table.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

section Generic

variable {α J : Type} {Y : J → Type} [Fintype α] [DecidableEq α]
    {μ : SlabSlack.Law J} {E : ∀ j, History α → Y j → Prop}
    {P : ∀ j, Table α → Y j → Prop} {c : ∀ j, Y j → Table α → ℝ} {C D : Finset (Stamp α)}
    {q b M r : ℕ} {δ : ℝ} {h : History α}

theorem selected_sub_mem (hc : C ⊆ D) (hm : μ.support.card ≤ M) :
    issue (available μ (menus E P c C)) (select μ E P c C h q b r δ) ∈
      offers D (experiments D M q b r δ) := by
  refine issue_mem (fun _ hw => hc (mem_filter.mp (available_sub μ E P c C hw)).1) ?_
  exact mem_image.mpr ⟨_,combined_mem μ h.toFinset q b δ (S := menus E P c C)
    (fun j _ => (menus_sub E P c C j).trans hc) hm,rfl⟩

end Generic

variable {α γ : Type} [Fintype α] [DecidableEq α] [LinearOrder γ]
    (E : Finset (α ↪ γ)) (P K L R k J N B : ℕ)
    (β : Type) [Fintype β] [DecidableEq β] (H : ℕ) (D : Finset (Table β → Prop))

def universal : Finset (Stamp β) :=
  (range (H+1)).biUnion fun s =>
    univ.biUnion fun U : Finset (Finset (Fin s)) => guarded E P K L R k J N B β ↥U D

theorem guarded_sub {s : ℕ} (hs : s ≤ H) (U : Finset (Finset (Fin s))) :
    guarded E P K L R k J N B β ↥U D ⊆ universal E P K L R k J N B β H D :=
  fun _ hw => mem_biUnion.mpr ⟨s,mem_range.mpr (Nat.lt_succ_of_le hs),
    mem_biUnion.mpr ⟨U,mem_univ _,hw⟩⟩

end
end SFM.RestrictionAudit.Setup
