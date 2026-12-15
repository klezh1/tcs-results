module

public import SFM.PriorCommonChoice
public import SFM.LiveProgressFull
public import SFM.SamplerTariffParcel
public import SFM.CenterUpdateJointShift

/-!
# Settling a sparse purchase on the surviving rows

New rows come with their own complete bill. In a patched row the
earlier tuple supplies the common measurements. The remainder of the
rows use their unaltered permits on the restricted set of inputs.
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


variable (X : R.SplitRows h (jointShift (fun i => (π.sample i).val) h))
    (H : B.Respects w X)
    {m : List (SetAt n)} {q : Finset ι}
    (hl : l ++ u.paid ⊆ m) (hr : q ⊆ D.ν.support)

theorem keep_rows {q : Finset ι} (hr : q ⊆ D.ν.support) : q ⊆ retainedRows u E := by
  intro o ho
  exact (retained_mem o).mpr ⟨((D.member o).mp (hr ho)).1,((D.member o).mp (hr ho)).2.1⟩

include hl hr

include H in
theorem carried (j : Design.Entries (Index g.size) R.center.birth.SlotIndex n)
    (i : (D₀).Groups j) (z : Rows (n^2)) (hz : X.patch j i z)
    (small : (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3)) :
    (jointShift (fun i => (π.sample i).val) h).claim J₀ D₀ g.labels m q j i z
      (B.stripPhases w j i z) :=
  (jointShift (fun i => (π.sample i).val) h).extend
    (H j i z (X.apart j i z hz) small) (List.Subset.trans prev_paid hl)
      (keep_rows (D := D) hr)

theorem permits
    (whole : ∀ j i z, X.full j i z →
      PortableStrip J₀ D₀ M (fun o => (π.sample o).val)
        g.labels m q h g.size_le R.picture.birth.card j i z)
    (part : ∀ j i z, X.patch j i z →
      PortableStrip J₀ D₀ M (fun o => (π.sample o).val)
        g.labels m q h g.size_le R.picture.birth.card j i z) :
    R.picture.stripsPaid m q h M := by
  intro j i z
  by_cases hf : X.full j i z
  · exact whole j i z hf
  by_cases hp : X.patch j i z
  · exact part j i z hp
  exact PortableStrip.restrict (hm := g.size_le) (hv := R.picture.birth.card)
    (X.old j i z hf hp) (List.Subset.trans prev_paid hl) (keep_rows (D := D) hr)

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
