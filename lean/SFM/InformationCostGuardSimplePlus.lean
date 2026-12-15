module
public import SFM.InformationCostGuardPlus
public import SFM.RelativeGainRefreshTime

/-!
# Deterministic first pass with observation-dependent extra addresses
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


theorem buy_simple_aux {extra : ℕ}
    (l : List (SetAt n)) (decode : C g)
    (h0 : List (SetAt n)) (more : Reply M.I → List (SetAt n))
    (bad : ι → Prop)
    (hc : ((l.length+extra : ℕ) : ℝ) ≤ budget π u hu b E f)
    (hlen : ∀ r, (more r).length ≤ extra)
    (hmore : h0 ⊆ l ++ u.paid)
    (hbad : (∑ i, (u.rows hu).p i * (if bad i then 1 else 0)) ≤ failure n / 2)
    (handle : ∀ v : Desk T G ι C, v.positive → Uniform P₀ π.sample v →
      u.paid ⊆ v.paid → l ⊆ v.paid →
      (∀ i, 0 < v.weight i → 0 < u.weight i) →
      (∀ i, 0 < v.weight i → ¬bad i ∧ more (FiniteMenu.observe M.target (π.sample i).val h0) ⊆ v.paid) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked decode)) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  let V := withAnswer P₀ (fun _ (_ : Unit) => True)
  have hw := Refresh.width π b u.data.past.time (u.rows hu) E f R.center.ready.opened hc
  refine R.adaptive_plus B (Guarded.collect () u.paid l (a := 0) le_rfl)
    (fun _ => decode) (fun _ _ => True) h0 more bad (by omega) hc hlen ?_ hbad ?_ ?_
  · intro i _ w he
    have ha := (Guarded.collect_path V (π.sample i) () l u.paid le_rfl he).1
    intro _ h
    exact (List.mem_append.mp (hmore h)).elim (fun hi => ha hi) (fun hi => mem_addresses hi _)
  · intro i _
    simp only [ite_true,Law.mean,mul_zero,sum_const_zero]
    unfold failure
    positivity
  intro v _ hv hf ha hb hz
  refine handle v hv hf ha ?_ hb (fun i hi => ⟨(hz i hi).2.1,(hz i hi).2.2.1⟩)
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hv.2.ne'
  obtain ⟨w,he,hl,_⟩ := (hz i ((hv.1 i).lt_of_ne hi.symm)).2.2.2
  exact List.Subset.trans (Guarded.collect_path V (π.sample i) () l u.paid le_rfl he).1 hl

end
end SFM.Prior.Control.Station
