module

public import SFM.LiveProgressPaidTotal
public import SFM.LiveProgressGridSize
public import SFM.CenterUpdateCalibration
public import SFM.RelativeGainFrontReceipt

/-!
# The exchange measurement at a visited station

The deterministic receipt for the front of the portfolio supplies both
types of masks. Its public list of strips is also the one used to set
the numerical exposure cap.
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

theorem active_card : Fintype.card (P₀).Index ≤ n :=
  (Fintype.card_le_of_injective _ (P₀).leader_injective).trans
    ((Fintype.card_fin _).le.trans (E.live.size_le.trans g.size_le))

include h in
theorem entry_card :
    Fintype.card (Design.Entries (Index g.size) R.center.birth.SlotIndex n) ≤ overhead n^16 :=
  h.entries R.center.birth.card R.center.birth.D

include h in
theorem factors :
    Embedding.factor (P₀).Index
      (Design.Coordinates (Index g.size) R.center.birth.SlotIndex n (mesh s))
      (Design.Distortion (Index g.size) (mesh s)) ≤ s.p 1 / 32 :=
  h.embedding_factor R.center.birth.card (D₀).tick R.active_card (R.entry_card h)

variable (reply : LiveProgress.Reply R.center.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : R.center.Thresholds) {r : Fin E.live.size ↪ ℕ}

local notation "V₀" => R.center.reached R.work.checked reply hc

theorem integral_paid (U : (V₀).site.Measurements r t₀)
    (Q : Strips.Decisions U.frame Y₀) (hM : M.Sized)
    (hf : (front T G C π h).paid u b E R.nextFile)
    (hm : ∀ o ∈ U.frame.ν.support, U.frame.B o = (D₀).total P₀ U.frame Y₀ Q o) :
    LiveProgress.Reply.Paid (ν := R.center.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums U.B :=
  (D₀).total_paid P₀ Y₀ U Q hM h (R.entry_card h) (R.front_primary h hf)
    (R.front_sparse h hf) hm

end
end SFM.Prior.Control.Station
