module
public import SFM.RelativeGainRefresh

/-!
# Success and failure of a charged installation

Every supported output either stops or installs the cache carried by
the physical experiment. A successful installation need not preserve
unused credit, since it may have paid for measurements reserved at birth.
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

structure Saved (c : C g) : Prop where
  outcome : (resultAt l).data = some c
  passes : p.passes u l
  stage : (v₀).data.stage = .work g b E (updated b E f hu K h c)
  ready : (updated b E f hu K h c).registers.Ready (target π) b (v₀).data.past.time
  positive : (v₀).positive
  remembered : Remembered v₀
  uniform : Uniform (M.observation.exactProblem IsSubmodular) π.sample v₀
  paid : u.paid ⊆ (v₀).paid
  previous : ∀ i, 0 < (v₀).weight i → 0 < u.weight i
  later : u.data.past.time < (v₀).data.past.time
  below : posted v₀ < s.p 63999968
  covered : ((v₀).paid.length : ℝ) ≤ posted v₀

theorem outcome (hp : Offer (π := π) p b E f hu)
    (hl : (q₀).supports π u l) :
    ((v₀).data.stage = .failed ∧ ((q₀).plan.passes u l → s.p 63999968 ≤ posted v₀)) ∨
    ∃ c, (resultAt l).data = some c ∧ p.passes u l ∧ posted v₀ < s.p 63999968 ∧
      (v₀).data.stage = .work g b E (updated b E f hu K h c) := by
  by_cases hh : p.passes u l ∧ posted u + amount < s.p 63999968
  · obtain ⟨c,hc⟩ := hp.success l hl.1 hl.2 hh.1
    refine .inr ⟨c,hc,hh.1,(post p b E f hu K h l).trans_lt hh.2,?_⟩
    rw [branch,ite_eq_left hh,hc]
    rfl
  · refine .inl ⟨(branch p b E f hu K h l).trans (ite_eq_right hh),fun ha => ?_⟩
    rw [post]
    exact le_of_not_gt (fun ht => hh ⟨ha,ht⟩)

theorem saved (hs : u.data.stage = .work g b E f) (hm : Remembered u)
    (hr : Uniform (M.observation.exactProblem IsSubmodular) π.sample u)
    (hd : f.registers.Ready (target π) b u.data.past.time)
    (hc : (u.paid.length : ℝ) + reserved f ≤ posted u)
    (hp : Offer (π := π) p b E f hu) (hl : (q₀).supports π u l) :
    ((v₀).data.stage = .failed ∧ ((q₀).plan.passes u l → s.p 63999968 ≤ posted v₀)) ∨
    ∃ c, Saved p b E f hu K h l c := by
  rcases outcome p b E f hu K h l hp hl with hx|⟨c,ho,hk,hb,hv⟩
  · exact .inl hx
  have ht := (q₀).later π u l hl
  exact .inr ⟨c,ho,hk,hv,f.registers.ready_mark (target π) (u.rows hu) E hd ht h,hl.2,
    hm.advance (leaving := fun _ => False) (stay_work hs id hv (fun _ => id)),
    (q₀).uniform π u l hr,(q₀).paid_subset π u l,(q₀).prior_row π u l,ht,hb,
    balance p b E f hu K h l hp hc hl⟩

end
end SFM.Prior.Control.Refresh
