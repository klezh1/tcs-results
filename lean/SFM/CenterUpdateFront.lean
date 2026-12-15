module

public import SFM.CenterUpdateResolve
public import SFM.RelativeGainFrontReceipt

/-!
# Provisional measurements in a cell of the front reply

The comparison lottery is chosen before its price stamp is available.
On the retained rows in this reply cell we can still use the true
transport cost as the provisional cap. This step asserts no payment
for that cost and uses no calibrated price pilot.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit InformationCost LiveProgress LiveProgress.Reset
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
    {m : List (SetAt n)} {μ : SlabSlack.Law ι}
    (hm : u.paid ⊆ m) (hc : R.center.cuts ⊆ m.toFinset)
    (ha : μ.support ⊆ R.center.law.support)
    (reply : LiveProgress.Reply μ (fun i => (π.sample i).val) M.target m)

local notation "P₀" => R.center.projection.active
local notation "t₀" => Design.scale P₀ R.center.birth.slot

include hm hc ha in
def frontReached :
    Site.Reached μ (fun i => (π.sample i).val) M.target m E.restriction (P₀).layout :=
  R.center.projection.reached (R.work.checked.paid.longer hm)
    (fun i hi => R.work.checked.good i ((R.center.kept i).mp (ha hi)).2) reply
    (fun i _ => (π.sample i).property) (fun i hi => R.center.retains i (ha hi))
    (fun _ ht => List.mem_toFinset.mp
      (hc (R.center.projection.threshold g.labels
        (cutLayout (g := g) R.center.anchor.screen.position) rfl ht)))

def provisional := (R.frontReached hm hc ha reply).site

def readings : (R.provisional hm hc ha reply).Measurements R.center.order t₀ :=
  R.center.projection.measurements (M := M) (D := f.stored π b R.work.checked.opened)
    (R.frontReached hm hc ha reply) R.center.order t₀
    (fun i hi => R.work.checked.good i ((R.center.kept i).mp (ha hi)).2)
    (fun _ => 0)
    (fun i => Transport.W (t₀).cost
      (Slab.balanced ((R.provisional hm hc ha reply).visit R.center.order i).g))
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (hm R.work.checked.paid.sampled)
    (fun _ _ => le_rfl)
    (fun i hi => R.work.screened R.work.checked.opened R.sampled i
      ((R.center.kept i).mp (ha hi)).1)

end
end SFM.Prior.Control.Station
