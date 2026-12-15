module

public import SFM.CenterUpdateEncounter
public import SFM.LiveProgressMeasure
public import SFM.SlabLocalStation

/-!
# Noncircular price and integral estimates from the available receipts

First calibrate the transport bound with zero as a temporary integral
estimate. The sparse decisions need only the law, the retained input
tables and the paid addresses. Replacing the temporary integral by
the resulting measured total leaves all three unchanged.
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

variable (reply : LiveProgress.Reply R.center.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : R.center.Thresholds) (r : Fin E.live.size ↪ ℕ)

local notation "V₀" => Center.reached R.center R.work.checked reply hc
local notation "t₀" => Reset.Design.scale R.center.projection.active R.center.birth.slot
local notation "w₀" => Reset.Design.both (R.design h) R.center.projection.active

open Reset

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h

theorem calibrated (hp : (pricePart T G C M π h).paid u b E R.nextFile)
    (Y : (D₀).Plans P₀) (rc : Receipts M π.sample u hu E D₀ P₀ Y) :
    ∃ V : (V₀).site.Measurements r t₀, ∃ Q : Strips.Decisions V.frame Y,
      (∀ o ∈ V.frame.ν.support, V.frame.B o = (D₀).total P₀ V.frame Y Q o) ∧
      V.frame.PilotCap s w₀ ∧
      LiveProgress.Reply.Paid (ν := R.center.law) (f := fun i => (π.sample i).val)
        (l := u.paid) M.sums V.M := by
  obtain ⟨p,hs⟩ := R.price hp
  obtain ⟨e,he⟩ := R.agreement p reply hc r
  let U := R.center.measurements R.work.checked reply hc r t₀ R.work.screened R.sampled
    (fun _ => 0) p.amount (fun _ _ => le_rfl) (p.calibrated R.center hs he)
  obtain ⟨Q⟩ := (D₀).decisions P₀ Y U rc.depth rc.paid
  let V := (D₀).measure P₀ Y U Q
  exact ⟨V,Q,(D₀).measured P₀ Y U Q,p.pilot R.center V.frame hs rfl rfl he,
    p.paid_amount R.center hs⟩

end
end SFM.Prior.Control.Station
