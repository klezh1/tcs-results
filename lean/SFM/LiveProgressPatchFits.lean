module
public import SFM.LiveProgressFull
public import SFM.InternalPricePatchFund

/-! # Each physical sparse job fits in the comparison menu. -/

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

theorem job_fits (hM : M.Ready)
    (j : Design.Entries (Index g.size) R.center.birth.SlotIndex n)
    (i : (D₀).Groups j) (z : Sparse.Parity.Rows (n^2))
    (a t : Fin (FiniteMenu.Parameters.repeats n)) :
    FiniteMenu.Schedule.Fits (B.stripJob w j i z a t).T.acts M :=
  (D₀).trial_fits P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) j i z M h
    R.center.birth.card (R.picture.screen.sites R.picture.count) (R.entry_card h)
    hM.sized hM.packet a t

def patchReceipts (m : List (SetAt n))
    (j : Design.Entries (Index g.size) R.center.birth.SlotIndex n)
    (i : (D₀).Groups j) (z : Sparse.Parity.Rows (n^2)) :=
  ∀ a t, ∃ reads, (B.stripJob w j i z a t).ProxyReceipt h.split_rate.choose π₀ M reads ∧
    reads ⊆ m

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
