module

public import SFM.PriorCommonSplit
public import SFM.LiveProgressRows
public import SFM.FiniteMenuFixedParcel

/-!
# Synchronizing the previously paid shifts and the new trials

The retained shifts are fixed before the new comparison lottery.
Whenever a pilot is actually used, its stored phase is the one whose
addresses were paid for. This includes rows with changed support.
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


variable {U : Retainer s n ι} (X : R.SplitRows h U)

def Respects (B : D.Pilots hf) (w : D.Word hf) (X : R.SplitRows h U) :=
  ∀ j i z, ¬ X.full j i z → (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3) →
    U.claim J₀ D₀ g.labels u.paid q₀ j i z (B.stripPhases w j i z)

theorem lock :
    ∃ old : (D₀).Cell → Option (Fin M.letters), B.usable old ∧
      ∀ w : D.Word hf, FiniteMenu.Batch.fixed old w.2.1 → B.Respects w X := by
  let keep (c : (D₀).Cell) :=
    ¬ X.full c.1 c.2.1 c.2.2 ∧ (D₀).height c.1 c.2.1 ≤ s.n ^ ((-1:ℝ)/3)
  have res (c : (D₀).Cell) (hc : keep c) :=
    X.retained c.1 c.2.1 c.2.2 hc.1 hc.2
  let Q (c : (D₀).Cell) := if hc : keep c then some (res c hc).choose else none
  refine ⟨B.freeze Q,D.phase_usable hf B Q ?_,?_⟩
  · intro c a ha
    dsimp only [Q] at ha
    split at ha
    · next hc =>
      cases Option.some.inj ha
      exact (res c hc).choose_spec.1
    · cases ha
  · intro w fixed j i z hf' hs
    let c : (D₀).Cell := ⟨j,i,z⟩
    have hc : keep c := ⟨hf',hs⟩
    have eq : Q c = some (res c hc).choose := dite_eq_left hc
    have eq' : B.stripPhases w j i z = (res c hc).choose :=
      B.decode_freeze Q fixed eq
    rw [eq']
    exact (res c hc).choose_spec.2

theorem replace {m : List (SetAt n)} {q : Finset ι} (H : B.Respects w X)
    (hl : l ++ u.paid ⊆ m) (hr : q ⊆ D.ν.support) (hs : ∀ i ∈ q, ¬ B.trials.bad w i)
    (fresh : ∀ j i z, X.full j i z → (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3) →
      U.claim J₀ D₀ g.labels m q j i z (B.stripPhases w j i z)) :
    (sideBook G π M h U).held R.picture m q := by
  intro j i z small
  refine ⟨B.stripPhases w j i z,D.phase_safe hf B w q hr hs ⟨j,i,z⟩,?_⟩
  by_cases he : X.full j i z
  · exact fresh j i z he small
  refine U.extend (H j i z he small) (List.Subset.trans prev_paid hl) ?_
  intro o ho
  exact (retained_mem o).mpr ⟨((D.member o).mp (hr ho)).1,((D.member o).mp (hr ho)).2.1⟩

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
