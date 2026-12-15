module
public import SFM.RelativeGainRefreshSaved

/-!
# The correctness obligations for a cache-refresh proposal

The virtual alarm contributes its actual rejection probability.
A failed check is terminal, and the time step is funded by either
a positive integer installation count or the reset fee.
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

private abbrev publicReplies (I : Type) [Fintype I] : Fintype (Reply I) := inferInstance

private theorem risk_eq {I J : Type} [Fintype I] [fr : Fintype (Reply I)]
    {N : Kernels.Menu (SetAt n) I J} (π : Input n ι) (u : Desk T G ι C)
    (hu : u.positive) (q : Proposal T ι B (File s G ι C) N)
    (he : q.alarm = fun _ l => ¬q.plan.passes u l) :
    q.risk π u hu = RelativeGain.Guard.rejection (N.exactProblem IsSubmodular) π.sample
      q.plan u hu := by
  cases (Subsingleton.elim (publicReplies I) fr)
  unfold Proposal.risk
  rw [he]
  rfl

theorem admissible
    (ht : ¬ (countdown s (A.review s π).hn (A.review s π).rank).done u)
    (hp : Offer (π := π) p b E f hu) :
    Admissible (A.review s π) s π u hu q₀ := by
  refine ⟨hp.length,fun h => (ht h).elim,fun h => False.elim h,?_,?_,
    fun h => (lt_irrefl (0:ℝ) h).elim⟩
  · rw [risk_eq π u hu q₀ rfl]
    exact hp.alarm
  · intro _ _ _ _ _ ha _
    exact Classical.byContradiction ha

theorem accepted
    (hc : Legal s π u) (hs : u.data.stage = .work g b E f)
    (ht : ¬ (countdown s (A.review s π).hn (A.review s π).rank).done u)
    (hm : Remembered u) (hr : Uniform (M.observation.exactProblem IsSubmodular) π.sample u)
    (hd : f.registers.Ready (target π) b u.data.past.time)
    (hw : (u.paid.length : ℝ) + reserved f ≤ posted u)
    (ha : active π b u.data.past.time (u.rows hu) E f)
    (hp : Offer (π := π) p b E f hu)
    (hl : (q₀).supports π u l)
    (handle : ∀ c, Saved p b E f hu K h l c → A.record v₀) :
    Accepted (A.review s π) s π u q₀ l := by
  have hpay : posted u + 1 ≤ posted v₀ := by
    rw [post]
    exact add_le_add_right (unit π b _ _ E f ha) _
  have htime : (countdown s (A.review s π).hn (A.review s π).rank).progress u v₀ :=
    .inr ⟨ht,.inl ⟨hpay,A.limit s π _⟩⟩
  have hprice : posted v₀ ≤ posted u + (q₀).price s u := by
    rw [post,price p b E f hu K h hs]
  rcases saved p b E f hu K h l hs hm hr hd hw hp hl with ⟨hv,hfail⟩ | ⟨c,good⟩
  · have hleg : Legal s π v₀ := by
      refine ⟨balance p b E f hu K h l hp hw hl,?_,?_,?_,?_⟩ <;> simp [stopped,hv]
    refine ⟨hleg,?_,fun _ hk hlt => ((hfail hk).not_gt hlt).elim,htime,
      no_work _ _ _ (fun _ _ _ _ he => by cases hv.symm.trans he),?_,hprice⟩
    · simp [Task.review,hv]
    · simp [dimension,hv, show ¬ (q₀).permanent from id]
  · exact charged_accept hc hs ht id id good.covered hpay hprice
      (fun he => (good.below.not_ge he).elim) (fun _ => ⟨_,good.stage⟩) (fun _ => handle c good)

theorem correct
    (hc : Legal s π u) (hs : u.data.stage = .work g b E f)
    (ht : ¬ (countdown s (A.review s π).hn (A.review s π).rank).done u)
    (hm : Remembered u) (hr : Uniform (M.observation.exactProblem IsSubmodular) π.sample u)
    (hd : f.registers.Ready (target π) b u.data.past.time)
    (hw : (u.paid.length : ℝ) + reserved f ≤ posted u)
    (ha : active π b u.data.past.time (u.rows hu) E f)
    (hp : Offer (π := π) p b E f hu)
    (handle : ∀ l c, Saved p b E f hu K h l c → A.record ((q₀).finish π u l)) :
    Correct (A.review s π) s π u hu q₀ :=
  ⟨admissible p b E f hu K h ht hp,fun l hl =>
    accepted p b E f hu K h l hc hs ht hm hr hd hw ha hp hl (handle l)⟩

end
end SFM.Prior.Control.Refresh
