module

public import SFM.RestrictionAuditSetupSelected

/-!
# Recovering a real phase after the finite choice

The winning code retains all data relevant to its price and accuracy.
A representative phase and its actual ticket can be recovered from
any realized code. The representative is common to every unknown table
giving that code. Its stored record remains usable on the paid history.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport SlabSlack
open scoped Classical
noncomputable section

variable {α J : Type} {Y : J → Type} [Fintype α] [DecidableEq α]
    (μ : SlabSlack.Law J) (E : ∀ j, History α → Y j → Prop)
    (P : ∀ j, Table α → Y j → Prop) (c : ∀ j, Y j → Table α → ℝ) (C : Finset (Stamp α))

def menus (j : J) := image (E j) (P j) (c j) C

omit [DecidableEq α] in
theorem menus_sub (j : J) : menus E P c C j ⊆ C := filter_subset _ _

omit [DecidableEq α] in
theorem phase_code {j : J} (hj : j ∈ μ.support) (y : Y j) :
    encode (Trial.paid μ E) (Trial.good P) (Trial.cost c) ⟨j,y⟩ =
      encode (E j) (P j) (c j) y := by
  simp [encode,Ticket,Trial.paid,Trial.good,Trial.cost,hj]
  ext u
  exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩

omit [DecidableEq α] in
theorem available_sub :
    available μ (menus E P c C) ⊆
      image (Trial.paid μ E) (Trial.good P) (Trial.cost c) C := by
  intro s hs
  obtain ⟨j,hj,hs⟩ := mem_biUnion.mp hs
  obtain ⟨hm,y,hy⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hm,⟨j,y⟩,(phase_code μ E P c hj y).trans hy⟩

theorem witness {j : J} {l : History α} {s : Stamp α}
    (hs : accept (menus E P c C j) l s) :
    ∃ y : Y j, E j l y ∧ c j y = s.cost ∧ ∀ f, P j f y = hit f s := by
  obtain ⟨y,hy⟩ := (mem_filter.mp hs.1).2
  subst s
  exact ⟨y,Ticket.get (permits_iff.mp hs.2),rfl,fun _ => rfl⟩

variable [Nonempty (Σ j, Y j)]

def unpack : Stamp α → (Σ j, Y j) :=
  decode (Trial.paid μ E) (Trial.good P) (Trial.cost c)

theorem unpack_ok {l : History α} {s : Stamp α}
    (hs : accept (available μ (menus E P c C)) l s) :
    Trial.paid μ E l (unpack μ E P c s) ∧
    Trial.cost c (unpack μ E P c s) = s.cost ∧
    ∀ f, Trial.good P f (unpack μ E P c s) = hit f s :=
  transfer (E := Trial.paid μ E) (P := Trial.good P) (c := Trial.cost c) (C := C)
    ⟨available_sub μ E P c C hs.1,hs.2⟩

end
end SFM.RestrictionAudit.Setup
