module
public import SFM.InformationCostGuardOrdinary

/-!
# Installing a timed ticket on the common menu

For an unprojected sampler the physical strategy can be selected directly
using the common reply at the current paid history. Only its own query
and signal caps enter the duration and cost estimate.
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

open FiniteMenu PriceTransport

variable {Y : Type} {q a : ℕ} {v : Goal (Fin n) Y}
    {h : History (Fin n)} {F : MeasuredSample.Forms (Fin n)}
    {ready : History (Fin n) → Y → Prop}

theorem install_timed
    (hd : Implements h q a (Ticket ready) v F)
    (hF : F ⊆ M.target) (hp : h ⊆ u.paid)
    (save : Y → C g) (good : ι → Y → Prop)
    (ht : q+a+1 ≤ n^50)
    (hc : (q : ℝ) ≤ amount + Refresh.reserved f)
    (hfail : ∀ i, 0 < u.weight i → v (π.sample i).val (miss (good i)) ≤ failure n)
    (handle : ∀ (w : Desk T G ι C) (z : Y),
      w.positive → u.paid ⊆ w.paid → (∀ i, 0 < w.weight i → 0 < u.weight i) →
      (Ticket ready).paid w.paid z → (∀ i, 0 < w.weight i → good i z) →
      L.holds w b E (Refresh.updated b E f hu K R.center.checked (save z))) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  obtain ⟨p,hs,hp'⟩ := hd M.target hF u.paid hp
  obtain ⟨r,hr⟩ := R.reply_ordinary
  refine R.adaptive B (p r) save good ht hc ?_ ?_
  · intro i hi
    have he := hp' (π.sample i).val (π.sample i).property (miss (good i))
    rw [hr i ((mem_ordinary u hu i).mpr hi)] at he
    exact (trial_payoff M.observation IsSubmodular (fun _ _ => True)
      (π.sample i) (p r) (miss (good i))).trans_le (he.trans_le (hfail i hi))
  intro w z hw ha hb hz
  refine handle w z hw ha hb ?_ (fun i hi => (hz i hi).1)
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hw.2.ne'
  obtain ⟨t,ht',ha',he⟩ := (hz i ((hw.1 i).lt_of_ne hi.symm)).2
  rw [ha',←he]
  exact (hs r).follows ht'

end
end SFM.Prior.Control.Station


