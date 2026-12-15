module

public import SFM.LiveProgressPatchFits
public import SFM.SamplerTariffCut
public import SFM.CenterUpdateJointShift

/-!
# Spending the combined sparse bank and exceptional reads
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

local notation "Patch" => Design.patchInvoice D₀ P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) π₀
local notation "Bank" => Design.fixedBank D₀ P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) π₀

theorem patch_paid (hM : M.Ready) (m : List (SetAt n))
    (j : Design.Entries (Index g.size) R.center.birth.SlotIndex n)
    (i : (D₀).Groups j) (z : Sparse.Parity.Rows (n^2))
    (hp : ∀ a t, Patch j i z a t ⊆ m.toFinset)
    (hb : ∀ a t, Bank j i z a t ⊆ m.toFinset) : B.patchReceipts w m j i z :=
  fun a t => (D₀).patchInvoice_receipt P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w)
    (B.stripPhases w) π₀ j i z a t h R.center.birth.card
    (B.job_fits w hM j i z a t) (hp a t) (hb a t)

set_option maxHeartbeats 600000 in
theorem patch_stored (hM : M.Ready) {m : List (SetAt n)} {rows : Finset ι}
    {patch : (D₀).FreshRows} (hp : B.patchDeposit w patch ⊆ m)
    (j : Design.Entries (Index g.size) R.center.birth.SlotIndex n)
    (i : (D₀).Groups j) (z : Sparse.Parity.Rows (n^2)) (hz : patch j i z)
    (hb : (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3) →
      (jointShift (fun o => (π.sample o).val) h).claim R.picture.projection
        D₀ g.labels m rows j i z (B.stripPhases w j i z)) :
    B.patchReceipts w m j i z := by
  apply B.patch_paid w hM
  · intro a t y hy
    exact List.mem_toFinset.mpr (hp (List.mem_toFinset.mp
      ((D₀).readList_mem patch Patch j i z hz a t hy)))
  · by_cases hs : (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3)
    · exact (joint_funded g.size_le (B.stripSamples w) (B.stripPhases w) (hb hs)).2
    have hc : (jointShift (fun o => (π.sample o).val) h).claim R.picture.projection
        D₀ g.labels m rows j i z (B.stripPhases w j i z) :=
      ⟨fun _ small => (hs small).elim, fun _ small => (hs small).elim⟩
    exact (joint_funded g.size_le (B.stripSamples w) (B.stripPhases w) hc).2

end
end SFM.Prior.Control.Station.FrontLaw.Pilots

