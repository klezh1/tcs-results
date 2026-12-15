module

public import SFM.SamplerTariffJoin
public import SFM.SamplerTariffFresh
public import SFM.LiveProgressRows
public import SFM.EpochCountsBank
public import SFM.SparsePatchMarks
public import SFM.InternalPricePatchInvoice

/-!
# Sparse charges for an actual pilot word

The measurements use the same sampled phase indices in all four
lists. The public invoice and the installation bounds do not require
the word to be a winner or even to have positive probability.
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



abbrev stripMarks := (D₀).rowMarks P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w)

abbrev patchSchedule (patch : (R.design h).FreshRows) :=
  (D₀).patchPool P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) patch (B.stripMarks w)

abbrev commonDeposit (full : (R.design h).FreshRows) :=
  (D₀).readList full ((D₀).fixedBank P₀ Y₀ S₀ V₀ A₀
    (B.stripSamples w) (B.stripPhases w) π₀)

theorem fresh_bill (full : (R.design h).FreshRows) (z : ℝ) (hM : M.Ready) (hn' : 0 ≤ z) (hl : (D₀).Loads P₀ full z) :
    ∃ I : B.fullInvoice w full z, ((B.fullPool w full).length:ℝ) ≤ s.p 31999824 ∧
      (FiniteMenu.Schedule.cost (B.fullPool w full) n:ℝ) ≤ s.p 31999839 ∧
      (I.fixed.length:ℝ) ≤ s.p 31999757 :=
  (D₀).tight_invoice P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) π₀ M full z
    h R.center.birth.card (R.picture.screen.sites R.picture.count) (R.entry_card h)
    hM.sized hM.packet h.split_rate.choose_spec.2.1 hn' hl

theorem bank_bill (full : (R.design h).FreshRows) (z : ℝ) (hn' : 0 ≤ z) (hl : (D₀).Loads P₀ full z) :
    ((B.commonDeposit w full).length:ℝ) ≤ (overhead n:ℝ)^3166 * z :=
  (D₀).bank_total P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) π₀ full
    h R.center.birth.card (R.entry_card h) h.split_rate.choose_spec.2.1 hn' hl

theorem patch_bill (patch : (R.design h).FreshRows) (z : ℝ) (hM : M.Ready)
    (hn' : 0 ≤ z) (hu' : z ≤ s.p 31999750) (ht : (D₀).PatchLoads P₀ patch z) :
    (D₀).PatchInvoice P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w)
      patch (B.stripMarks w) M z :=
  (D₀).patch_invoice P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w)
    patch (B.stripMarks w) M z h R.center.birth.card (R.picture.screen.sites R.picture.count)
    (R.entry_card h) hM.sized hM.packet h.split_rate.choose_spec.2.1 hn' ht
    ((D₀).mark_count P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) patch) hu'

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
