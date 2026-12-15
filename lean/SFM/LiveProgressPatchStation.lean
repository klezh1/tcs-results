module

public import SFM.LiveProgressPatch
public import SFM.FrozenBankPayment

/-!
# Reusing the stored component of a sparse pilot

The charged patch and the retained common anchors together fund the complete
row. Its choices are replayed with proxy receipts on the current support.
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

variable {m : List (SetAt n)} {q : Finset ι}
    (hl : l ++ u.paid ⊆ m) (hsub : q ⊆ D.ν.support)
    (safe : ∀ o ∈ q, ¬ B.trials.bad w o)

include hl hsub safe

set_option maxHeartbeats 800000 in
theorem portable_patch (hM : M.Ready)
    {patch : (D₀).FreshRows}
    (funded : Design.Funded P₀ (fun o => (π.sample o).val)
      E.restriction.labels m q (B.patchSchedule w patch))
    (hp : B.patchDeposit w patch ⊆ m)
    (j : Design.Entries (Index g.size) R.center.birth.SlotIndex n)
    (i : (D₀).Groups j) (z : Sparse.Parity.Rows (n^2)) (hz : patch j i z)
    (claim : (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3) →
      (jointShift (fun o => (π.sample o).val) h).claim R.picture.projection
        D₀ g.labels m q j i z (B.stripPhases w j i z)) :
    PortableStrip R.picture.projection D₀ M (fun o => (π.sample o).val)
      g.labels m q h g.size_le R.picture.birth.card j i z := by
  intro _ _ _ _ _ J' _ D' i' p hh
  exact B.portable_row w hl hsub safe (patch := patch) funded j i z hz
    (fun a t small =>
      (joint_funded g.size_le (B.stripSamples w) (B.stripPhases w) (claim small)).1 a t small)
    (B.patch_stored w hM hp j i z hz claim) J' D' i' p hh

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
