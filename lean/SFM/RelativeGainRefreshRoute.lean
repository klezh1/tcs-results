module
public import SFM.RelativeGainRefreshCorrect

/-!
# Cache refresh supplies a full route

The old ledger pays before the observation. A successful pilot writes
its measured cache into the updated ledger while an exhausted or failed
pilot stops without opening another epoch.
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

theorem counts (hs : u.data.stage = .work g b E f) (hp : Offer (π := π) p b E f hu) :
    Instructions (File.records G ι C) π u hu q₀ := by
  refine ⟨fun he => (he trivial).elim,fun _ => ⟨g,b,E,f,hs,h,le_rfl,le_rfl⟩,?_,?_⟩
  · intro _ he
    cases hs.symm.trans he
  intro g' b' E' d he l hl E'' d' hh
  cases hs.symm.trans he
  rcases outcome p b E f hu K h l hp hl with ⟨hj,_⟩|⟨c,_,_,_,hj⟩
  · cases hj.symm.trans hh
  cases hj.symm.trans hh
  exact (f.registers.after_mark (target π) b u.data.past.time (u.rows hu) E
    (marking := True) trivial h).symm

theorem restarts (hp : Offer (π := π) p b E f hu) :
    Restart (File.records G ι C) π u hu q₀ := by
  apply Restart.stays
  intro l hl
  rcases outcome p b E f hu K h l hp hl with ⟨hj,_⟩ | ⟨_,_,_,_,hj⟩
  · exact .inr (by simp [stopped,hj])
  · exact .inl (by simp [check,hj])

theorem graph (hs : u.data.stage = .work g b E f) (hp : Offer (π := π) p b E f hu)
    (hstop : ¬ K.continues) :
    (File.view G ι C).Local s π (fun _ => (q₀).forecast) u hu q₀ := by
  have hr : FilterAccess.Reports (D := File.view G ι C) (u := u) (hu := hu)
      (π := π) (d := f) (q := q₀) K :=
    ⟨iff_of_true trivial (K.exited hstop).1, (K.exited hstop).1.symm, id⟩
  apply hr.done hs hstop
  intro l hl
  rcases outcome p b E f hu K h l hp hl with ⟨hj,_⟩ | ⟨c,_,_,_,hj⟩
  · exact .inl fun _ _ _ _ he => by cases hj.symm.trans he
  · exact .inr ⟨updated b E f hu K h c,hj,rfl,rfl,fun hm => by cases hm⟩

theorem route
    (hc : Legal s π u) (hs : u.data.stage = .work g b E f)
    (ht : ¬ (countdown s (A.review s π).hn (A.review s π).rank).done u)
    (hm : Remembered u) (hr : Uniform (M.observation.exactProblem IsSubmodular) π.sample u)
    (hd : f.registers.Ready (target π) b u.data.past.time)
    (hw : (u.paid.length : ℝ) + reserved f ≤ posted u)
    (ha : active π b u.data.past.time (u.rows hu) E f)
    (hp : Offer (π := π) p b E f hu)
    (hstop : ¬ K.continues) (hdrift : Program.Drift s π (File.view G ι C) u hu f)
    (handle : ∀ l c, Saved p b E f hu K h l c → A.record ((q₀).finish π u l)) :
    Route A π M.target u hu q₀ := by
  refine ⟨correct p b E f hu K h hc hs ht hm hr hd hw ha hp handle,
    counts p b E f hu K h hs hp, restarts p b E f hu K h hp,
    graph p b E f hu K h hs hp hstop,?_,fun _ ha => False.elim ha⟩
  intro _ _ _ _ _ he
  cases hs.symm.trans he
  exact hdrift

end
end SFM.Prior.Control.Refresh
