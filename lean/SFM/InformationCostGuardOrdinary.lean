module
public import SFM.InformationCostGuardTicket

/-!
# All ordinary rows at the moment of purchase

The cache check is charged to the full posterior. This law has exactly
the rows of positive weight, including any previously erased ones.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open Kernels PolicyTrace MeasuredSample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
  (B : Type) [Fintype B]

local notation "P₀" => (M.observation.exactProblem IsSubmodular)
local notation "x₀" => (π.sample)
local notation "amount" => (Refresh.fee π b u.data.past.time (u.rows hu) E f)

open FiniteMenu

section
variable {Q σ : Type} (a : State ι Q σ) (ha : a.positive)

def ordinary : SlabSlack.Law ι :=
  supported (a.rows ha) (fun _ => True) (by
    simpa [prob,flag] using (show 0 < ∑ i, (a.rows ha).p i by
      rw [(a.rows ha).total]; exact zero_lt_one))

theorem mem_ordinary (i : ι) : i ∈ (ordinary a ha).support ↔ 0 < a.weight i := by
  rw [ordinary,mem_supported,true_and,a.support]

end

include R in
theorem reply_ordinary :
    ∃ r, ∀ i ∈ (ordinary u hu).support, FiniteMenu.observe M.target (π.sample i).val u.paid = r := by
  obtain ⟨r,hr⟩ := R.work.uniform
  exact ⟨r,fun i hi => hr i ((mem_ordinary u hu i).mp hi)⟩

end
end SFM.Prior.Control.Station
