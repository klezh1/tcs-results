module

public import SFM.SamplerTariffPilot
public import SFM.InternalPriceCommonInvoice
public import SFM.RepairLossPaid

/-!
# The common schedule and exceptional deterministic reads
-/

@[expose] public section
namespace SFM.Prior.Control.Station.FrontLaw.Pilots
open Finset Budget Movement RestrictionAudit InformationCost
open LiveProgress LiveProgress.Reset LiveProgress.Reset.Projection
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    {R : Station L M π hn t u hu b E f K} {l : List (SetAt n)} {r : Reply M.I}
    {h : Large s n} {hf : R.Purchase (front T G C π h) (3/16) l}
    {D : R.FrontLaw l r} (B : D.Pilots hf) (w : D.Word hf)

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h
local notation "Y₀" => R.picture.strips h
local notation "S₀" => And.left h.split_rate.choose_spec
local notation "V₀" => h.boost R.center.birth.card
local notation "A₀" => le_trans (le_of_eq (Fintype.card_fin E.live.size)) (le_trans E.live.size_le g.size_le)
local notation "π₀" => RestrictionAudit.expand E.restriction.labels


abbrev commonSchedule (full : (R.design h).FreshRows) :=
  (D₀).commonPool P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) full

abbrev patchDeposit (patch : (R.design h).FreshRows) :=
  (D₀).readList patch ((D₀).patchInvoice P₀ Y₀ S₀ V₀ A₀
    (B.stripSamples w) (B.stripPhases w) π₀)

theorem common_bill (full : (R.design h).FreshRows) (z : ℝ) (hM : M.Ready) (hn' : 0 ≤ z)
    (hl : (D₀).Loads P₀ full z) :
    (D₀).CommonInvoice P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w)
      full M z :=
  (D₀).common_invoice P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w)
    full M z h R.center.birth.card (R.picture.screen.sites R.picture.count)
    (R.entry_card h) hM.sized hM.packet h.split_rate.choose_spec.2.1 hn' hl

theorem cut_bill (patch : (R.design h).FreshRows) (z : ℝ) (hn' : 0 ≤ z)
    (ht : (D₀).PatchLoads P₀ patch z) :
    ((B.patchDeposit w patch).length:ℝ) ≤ (overhead n:ℝ)^3199 * z :=
  (D₀).patchInvoice_total P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) π₀ patch
    h R.center.birth.card (R.entry_card h) h.split_rate.choose_spec.2.1 hn' ht

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
