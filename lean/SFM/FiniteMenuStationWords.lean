module

public import SFM.FiniteMenuFrontLaw
public import SFM.FiniteMenuLivePacket
public import SFM.CenterUpdateFront
public import SFM.LiveProgressGridSize
public import SFM.LiveProgressStationBill

/-!
# Launching one packet on a retained front

The true transport cost is used only as a provisional cap in the proof.
Neither the generated trial laws nor their failure probabilities depend
on measuring that cap. All paid data needed for the trials are already
on the front.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)

variable {l : List (SetAt n)} {r : Reply M.I} (h : Large s n)
  (hf : R.Purchase (front T G C π h) (3/16) l)

def afterFront (u : Desk T G ι C) (l : List (SetAt n)) : Desk T G ι C :=
  { u with paid := l ++ u.paid }

theorem prev_paid : u.paid ⊆ l ++ u.paid :=
  fun _ hi => List.mem_append.mpr (Or.inr hi)

include hf in
theorem front_ok : (front T G C π h).paid (afterFront u l) b E R.nextFile :=
  hf.pays prev_paid (fun _ hi => List.mem_append.mpr (Or.inl hi)) (fun _ => id)

namespace FrontLaw
variable {R h} (D : R.FrontLaw l r)

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h
local notation "Y₀" => R.picture.strips h
local notation "t₀" => LiveProgress.Reset.Design.scale P₀ R.center.birth.slot

def site :=
  R.provisional prev_paid (R.front_cuts h (R.front_ok h hf)) D.sub D.read

def values : (D.site hf).Measurements R.center.order t₀ :=
  R.readings prev_paid (R.front_cuts h (R.front_ok h hf)) D.sub D.read

abbrev Pilots := (D₀).Launches P₀ (D.values hf) Y₀ h.split_rate.choose_spec.1

theorem pilots (hM : M.Ready) : Nonempty (D.Pilots hf) :=
  (D₀).launches P₀ (D.values hf) Y₀ h.split_rate.choose_spec.1 h hM
    (R.front_primary h (R.front_ok h hf)) (R.front_sparse h (R.front_ok h hf))

abbrev Code := (D₀).PilotCode P₀ (D.values hf)

abbrev Word := (D₀).PilotWord P₀ (D.values hf)

abbrev Bill := (D₀).Invoice P₀ (D.values hf) ((1/4) * budget π u hu b E f)

variable {D hf} (B : D.Pilots hf) (Z : D.Bill hf)

theorem packet_risk (i : ι) (hi : i ∈ D.ν.support) :
    (B.complete Z).law.mean (fun w => if (B.complete Z).bad w i then 1 else 0) ≤
      failure n / 2 := by
  apply (B.risk Z h (R.entry_card h) i hi).trans
  exact div_le_div_of_nonneg_left (show 0 ≤ failure n by unfold failure; positivity)
    (by norm_num) (by norm_num)

end FrontLaw
end
end SFM.Prior.Control.Station
