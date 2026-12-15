module

public import SFM.LiveProgressRows
public import SFM.LiveProgressPortable

/-!
# Spending a full invoice on a live sparse row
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
    {pool : List (BaseField.Instruction (Fin E.live.size) R.center.projection.active.Index)}
    (hl : l ++ u.paid ⊆ m) (hsub : q ⊆ D.ν.support)
    (safe : ∀ o ∈ q, ¬ B.trials.bad w o)
    (funded : Design.Funded R.center.projection.active (fun o => (π.sample o).val)
      E.restriction.labels m q pool)

include hl hsub safe funded

set_option maxHeartbeats 600000 in
theorem portable_full {full : (D₀).FreshRows} {cost : ℝ}
    (I : B.fullInvoice w full cost)
    (hp : B.fullPool w full ⊆ pool) (hf' : I.fixed ⊆ m)
    (j : Design.Entries (Index g.size) R.center.birth.SlotIndex n)
    (i : (D₀).Groups j) (z : Sparse.Parity.Rows (n^2)) (hz : full j i z) :
    PortableStrip R.picture.projection D₀ M (fun o => (π.sample o).val)
      g.labels m q h g.size_le R.picture.birth.card j i z := by
  refine PortableStrip.purchased (U := D.values hf) h g.size_le R.picture.birth.card
    B w hl hsub safe funded j i z ?_
  intro a t
  obtain ⟨reads,hr,hs⟩ := I.receipts j i z hz a t
  have ht : (B.stripJob w j i z a t).T.acts ⊆ B.stripPool w j i z :=
    (D₀).rowPool_mem P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) j i z a t
  have hk : B.stripPool w j i z ⊆ B.fullPool w full :=
    (D₀).mask_row P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) full j i z hz
  exact ⟨List.Subset.trans ht (List.Subset.trans hk hp),reads,hr,List.Subset.trans hs hf'⟩

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
