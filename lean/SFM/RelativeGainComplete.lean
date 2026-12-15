module
public import SFM.RelativeGainRefreshRoute
public import SFM.PriorStationDecision

/-!
# Certifying a cache pilot only on its complete words

A pilot can be modified to withhold its payload on incomplete words.
All public decisions, calls, alarms and complete outputs are preserved.
This lets a provider prove the local purchase rule directly from a
complete execution of its plan.
-/

@[expose] public section
namespace SFM.Prior.Control.Refresh
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι B : Type} [Fintype ι] [Fintype B]
    {s : Scale} {G : Grid s n} {C : Ground n → Type}
    {A : Task T ι (File s G ι C)} {π : Input n ι} {M : FiniteMenu.Global n}
    {u : Desk T G ι C} {g : Ground n}

variable (p : CachePlan ι B M (C g)) (b : ℕ) (E : Epoch g ι) (f : File s G ι C g)
    (hu : u.positive)
    (K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store)
    (h : (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)

local notation "amount" => (fee π b u.data.past.time (u.rows hu) E f)
local notation "fresh" => (f.afterTest π b u.data.past.time (u.rows hu) E K h)
local notation "resultAt" => (p.finish (M.observation.exactProblem IsSubmodular) π.sample u)

local notation "q₀" => (proposal p b E f hu K h)
variable (l : Tape M.I B)
local notation "v₀" => (Proposal.finish q₀ π u l)

def complete : CachePlan ι B M (C g) :=
  {p with close := fun w z => if w.length = p.length then p.close w z else none}

local notation "q₁" => (proposal (complete p) b E f hu K h)
local notation "v₁" => (Proposal.finish q₁ π u l)

theorem complete_offer (hp : Offer (π := π) p b E f hu) :
    Offer (π := π) (complete p) b E f hu := by
  refine ⟨hp.length,hp.alarm,hp.calls,?_⟩
  intro w hl hv hs
  obtain ⟨c,hc⟩ := hp.success w hl hv hs
  refine ⟨c,?_⟩
  change (if w.length = p.length then _ else none) = some c
  rw [ite_eq_left (show w.length = p.length from hl)]
  exact hc

private theorem ext_node {v w : Desk T G ι C}
    (h₁ : v.data.past = w.data.past) (h₂ : posted v = posted w)
    (h₃ : v.data.stage = w.data.stage) (h₄ : v.paid = w.paid) (h₅ : v.weight = w.weight) :
    v = w := by
  rcases v with ⟨⟨_,_,_⟩,_,_⟩
  rcases w with ⟨⟨_,_,_⟩,_,_⟩
  simp only [posted] at h₁ h₂ h₃ h₄ h₅
  simp [h₁,h₂,h₃,h₄,h₅]

theorem complete_finish (hl : l.length = p.length) : v₁ = v₀ := by
  refine ext_node rfl rfl ?_ rfl rfl
  rw [branch,branch]
  have hd : ((complete p).finish (M.observation.exactProblem IsSubmodular) π.sample u l).data =
      (resultAt l).data := ite_eq_left hl
  rw [hd]
  rfl

theorem complete_saved (c : C g) (hs : Saved (complete p) b E f hu K h l c) :
    l.length = p.length ∧ Saved p b E f hu K h l c := by
  have hc := hs.outcome
  change (if l.length = p.length then (resultAt l).data else none) = some c at hc
  split at hc
  · next hl =>
    have he := complete_finish p b E f hu K h l hl
    refine ⟨hl,hc,hs.passes,?_,hs.ready,hs.positive,?_,hs.uniform,
      hs.paid,hs.previous,hs.later,hs.below,hs.covered⟩
    · rw [← he]
      exact hs.stage
    · rw [← he]
      exact hs.remembered
  · cases hc

end
end SFM.Prior.Control.Refresh

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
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
  {B : Type} [Fintype B]

theorem bought_of_complete
    (p : Refresh.CachePlan ι B M (C g)) (hp : Refresh.Offer (π := π) p b E f hu)
    (handle : ∀ l c, l.length = p.length →
      Refresh.Saved p b E f hu K R.center.checked l c →
      L.holds ((Refresh.proposal p b E f hu K R.center.checked).finish π u l) b E
        (Refresh.updated b E f hu K R.center.checked c)) :
    ∃ q : Refresh.CachePlan ι B M (C g), R.bought q := by
  refine ⟨_,Refresh.complete_offer p b E f hu hp,?_⟩
  intro l c h
  obtain ⟨hl,hs⟩ := Refresh.complete_saved p b E f hu K R.center.checked l c h
  rw [Refresh.complete_finish p b E f hu K R.center.checked l hl]
  exact handle l c hl hs

end
end SFM.Prior.Control.Station
