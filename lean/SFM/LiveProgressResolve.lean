module

public import SFM.LiveProgressStationBill
public import SFM.CenterUpdateResolve
public import SFM.SlabLocalDecision

/-!
# Common measurements before selecting a profitable experiment

At one visited station the front receipts pay for the calendar of
masks and the stored price receipt supplies the transport cap. Those
two pieces determine the support-wide sign test before any division by
the measured scale. A zero sign already gives the stopping decision.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit InformationCost LiveProgress LiveProgress.Reset
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n} {b t : ℕ}
    {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {E : Epoch g ι} {f : File s G ι C g}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K) (h : Large s n)

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h
local notation "Y₀" => R.picture.strips h
local notation "t₀" => Design.scale P₀ R.center.birth.slot
local notation "w₀" => Design.both D₀ P₀

/-- This information is fixed by the incoming observations and the
two stored receipts. The support need not have positive scale. -/
structure Observed where
  cuts : R.center.Thresholds
  V : (R.center.reached R.work.checked R.readout cuts).site.Measurements R.center.order t₀
  Q : Strips.Decisions V.frame Y₀
  sum : ∀ i ∈ V.frame.ν.support, V.frame.B i = (D₀).total P₀ V.frame Y₀ Q i
  paid : V.frame.PaidTerms M (fun i => (π.sample i).val) u.paid
  pilot : V.frame.PilotCap s w₀
  tail : (V.frame.N : ℝ) ≤ s.p 160001
  source : PriceTransport.Register.Source s n g.size (fun i => (π.sample i).val) u.paid V.frame

theorem observe_price (hM : M.Sized)
    (hw : FiniteMenu.Listed M.numbers (s.p (-31999680)))
    (hg : FiniteMenu.Listed M.numbers (s.p (-32000704)))
    (hk : FiniteMenu.Listed M.numbers (s.p (-1025)))
    (hf : (front T G C π h).paid u b E R.nextFile)
    (hp : (pricePart T G C M π h).paid u b E R.nextFile) :
    Nonempty (R.Observed h) := by
  have hc := R.center.paid_thresholds (R.front_cuts h hf)
  obtain ⟨p,hp⟩ := R.price hp
  obtain ⟨V,Q,hm,_,pilot,tail,⟨src⟩,paid⟩ :=
    R.calibrates R.readout hc R.center.order p hp Y₀ (R.front_receipts h hM hf)
  exact ⟨⟨hc,V,Q,hm,R.slab_prices R.readout hc V hw hg hk
    (R.integral_paid h R.readout hc V Q hM hf hm) paid,pilot,tail,src⟩⟩

namespace Observed

variable {R h} (A : R.Observed h)

theorem on_rows : (P₀).OnRows A.V.frame :=
  R.center.on_rows R.work.checked R.readout A.cuts R.center.order t₀ A.V

theorem decide (B : Type) [Fintype B]
    (data : ∀ hp : A.V.frame.Positive, A.V.frame.SlabTest s (testsAt M π.sample B s u hu) →
      A.V.frame.Data s (testsAt M π.sample B s u hu) hp) :
    Station.decision M B π u hu E :=
  R.decide_live R.readout A.cuts A.V B A.paid data

end Observed
end
end SFM.Prior.Control.Station
