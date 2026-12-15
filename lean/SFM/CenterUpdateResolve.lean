module

public import SFM.CenterUpdateCalibration
public import SFM.SlabLocalDecision
public import SFM.SlabLocalTail
public import SFM.PriceTransportAmount

/-!
# Reading the common response and resolving a calibrated station
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n} {b t : ℕ}
    {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {E : Epoch g ι} {f : File s G ι C g}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K)
    {h : Large s n}

def readout : LiveProgress.Reply R.center.law (fun i => (π.sample i).val) M.target u.paid :=
  ⟨R.work.uniform.choose, fun i hi => (R.work.uniform.choose_spec i
    ((R.center.kept i).mp hi).2).symm⟩

variable (reply : LiveProgress.Reply R.center.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : R.center.Thresholds) (r : Fin E.live.size ↪ ℕ)

local notation "V₀" => Center.reached R.center R.work.checked reply hc
local notation "t₀" => Reset.Design.scale R.center.projection.active R.center.birth.slot
local notation "w₀" => Reset.Design.both (R.design h) R.center.projection.active

open Reset

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h

theorem calibrates (p : Price M π h b R.center.anchor.old) (hs : p.Paid u E)
    (Y : (D₀).Plans P₀) (rc : Receipts M π.sample u hu E D₀ P₀ Y) :
    ∃ V : (V₀).site.Measurements r t₀, ∃ Q : Strips.Decisions V.frame Y,
      (∀ o ∈ V.frame.ν.support, V.frame.B o = (D₀).total P₀ V.frame Y Q o) ∧
      V.M = p.amount ∧ V.frame.PilotCap s w₀ ∧ (V.frame.N : ℝ) ≤ s.p 160001 ∧
      Nonempty (PriceTransport.Register.Source s n g.size (fun i => (π.sample i).val) u.paid V.frame) ∧
      LiveProgress.Reply.Paid (ν := R.center.law) (f := fun i => (π.sample i).val)
        (l := u.paid) M.sums V.M := by
  obtain ⟨e,he⟩ := R.agreement p reply hc r
  let U := R.center.measurements R.work.checked reply hc r t₀ R.work.screened R.sampled
    (fun _ => 0) p.amount (fun _ _ => le_rfl) (p.calibrated R.center hs he)
  obtain ⟨Q⟩ := (D₀).decisions P₀ Y U rc.depth rc.paid
  let V := (D₀).measure P₀ Y U Q
  exact ⟨V,Q,(D₀).measured P₀ Y U Q,rfl,p.pilot R.center V.frame hs rfl rfl he,
    h.live_tail,⟨p.absolute R.center V.frame hs rfl rfl he⟩,p.paid_amount R.center hs⟩

end
end SFM.Prior.Control.Station
