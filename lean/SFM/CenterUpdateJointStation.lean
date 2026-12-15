module

public import SFM.CenterUpdateJointShift
public import SFM.PriorCommonChoice
public import SFM.SamplerTariffCut

/-!
# Updating persistent pilot receipts on a realized station

The full rows use the two common receipts bought at this visit.
On a patched row both lists are obtained from the shift that was fixed
before sampling. A coarse row has no retained measurements.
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

variable {X : R.SplitRows h (jointShift (fun o => (π.sample o).val) h)}

set_option maxHeartbeats 550000 in
theorem fresh_shift {m : List (SetAt n)} {q : Finset ι} {full : (D₀).FreshRows}
    (hp : Design.Funded P₀ (fun o => (π.sample o).val) E.restriction.labels m q
      (B.commonSchedule w full))
    (hb : B.commonDeposit w full ⊆ m)
    (j : Design.Entries (Index g.size) R.center.birth.SlotIndex n)
    (i : (D₀).Groups j) (z : Rows (n^2))
    (hz : full j i z) (_small : (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3)) :
    (jointShift (fun o => (π.sample o).val) h).claim J₀ D₀ g.labels m q j i z
      (B.stripPhases w j i z) :=
  joint_paid g.size_le (B.stripSamples w) (B.stripPhases w) hz hp hb

set_option maxHeartbeats 750000 in
theorem funded_stored (H : B.Respects w X)
    (j : Design.Entries (Index g.size) R.center.birth.SlotIndex n)
    (i : (D₀).Groups j) (z : Rows (n^2)) (hf' : ¬ X.full j i z)
    (m : List (SetAt n)) (q : Finset ι) (hl : u.paid ⊆ m) (hq : q ⊆ retainedRows u E) :
    (∀ a b small, Design.Funded P₀ (fun o => (π.sample o).val) E.restriction.labels m q
      ((D₀).commonActs P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) j i z a b small)) ∧
    ∀ a b, (D₀).fixedBank P₀ Y₀ S₀ V₀ A₀ (B.stripSamples w) (B.stripPhases w) π₀ j i z a b
      ⊆ m.toFinset := by
  by_cases hs : (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3)
  · have h' := (jointShift (fun o => (π.sample o).val) h).extend (H j i z hf' hs) hl hq
    exact joint_funded g.size_le (B.stripSamples w) (B.stripPhases w) h'
  refine ⟨fun _ _ small => (hs small).elim,?_⟩
  intro a b
  unfold Design.fixedBank
  rw [dite_eq_right hs]
  exact Finset.empty_subset _

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
