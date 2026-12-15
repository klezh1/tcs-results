module

public import SFM.PriorCommonRenew
public import SFM.CenterUpdateJointStation
public import SFM.LiveProgressPatchStation

/-!
# The sparse invoice closes on every word

All row types must operate on the same list of oracle addresses and
on the same posterior. The whole and patched rows draw from two
portions of one bill. On an untouched row we use the previous record.
-/

@[expose] public section
namespace SFM.Prior.Control.Station.FrontLaw.Pilots
open Finset Budget Movement RestrictionAudit InformationCost
open LiveProgress LiveProgress.Reset LiveProgress.Reset.Projection
open EpochCounts (Grid)
open Sparse.Parity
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
local notation "J₀" => R.picture.projection
local notation "D₀" => R.design h
local notation "Y₀" => R.picture.strips h
local notation "S₀" => And.left h.split_rate.choose_spec
local notation "V₀" => h.boost R.center.birth.card
local notation "A₀" => le_trans (le_of_eq (Fintype.card_fin E.live.size)) (le_trans E.live.size_le g.size_le)
local notation "π₀" => RestrictionAudit.expand E.restriction.labels
local notation "q₀" => retainedRows u E


variable (X : R.SplitRows h (jointShift (fun o => (π.sample o).val) h))

set_option maxHeartbeats 850000 in
theorem supply_word (hM : M.Ready) (H : B.Respects w X) :
    ∃ a : R.Parcel, D.servesWord (sideBook G π M h (jointShift (fun i => (π.sample i).val) h))
      hf B w a := by
  obtain ⟨a,I,hf₁,hf₂,hc₁,hc₂,hp₁,hp₂⟩ :=
    B.sparseRows w X.full X.patch X.z hM X.nonneg X.small X.budgeted X.whole X.localCost
  refine ⟨a,?_⟩
  intro m q hl hfix hr hs funded
  constructor
  · refine permits (D := D) X hl hr ?_ ?_
    · exact B.portable_full w hl hr hs funded I hf₂ (List.Subset.trans hf₁ hfix)
    · intro j i z hz
      exact B.portable_patch w hl hr hs hM
        (funded.restrict hp₂ (List.Subset.refl _) (Finset.Subset.refl _))
        (List.Subset.trans hp₁ hfix) j i z hz (B.carried w X H hl hr j i z hz)
  · refine B.replace w X H hl hr hs ?_
    exact B.fresh_shift w (funded.restrict hc₂ (List.Subset.refl _) (Finset.Subset.refl _))
      (List.Subset.trans hc₁ hfix)

include X in
theorem sparse_plan (hM : M.Ready) :
    Nonempty (D.SparsePlan (sideBook G π M h (jointShift (fun i => (π.sample i).val) h))
      hf B) := by
  obtain ⟨old,hc,hold⟩ := B.lock X
  exact D.plan_of_fixed _ hf B hc (fun w hw => B.supply_word w X hM (hold w hw))

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
