module

public import SFM.FiniteMenuStationWords
public import SFM.EpochCountsMask
public import SFM.SparseRowPool
public import SFM.SparseWordPool

/-! # Sparse jobs indexed by the public word at a live station. -/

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

abbrev stripSamples := (D₀).samples P₀ Y₀ S₀ B.strips w.2.2
abbrev stripPhases := (D₀).phases P₀ S₀ B.sized w.2.1

abbrev stripJob := (D₀).trialJob P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w)
abbrev stripPool := (D₀).rowPool P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w)
abbrev fullPool := (D₀).maskPool P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w)
abbrev fullInvoice := (D₀).MaskedInvoice P₀ Y₀ S₀ V₀ A₀
  (B.stripSamples w) (B.stripPhases w) π₀ M

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
