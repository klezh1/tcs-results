module
public import SFM.RelativeGainEarlyRoute
public import SFM.FilterBoardTick

/-!
# A profitable observation after a completed filter sweep

The sweep has no outgoing merge and no more rows to remove. Its store
and the marking record advance at the pre-test time. The previously
paid cache persists throughout the test.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι B : Type} [Fintype ι] [Fintype B]
    {s : Scale} {G : Grid s n} {C : Ground n → Type}
    {A : Task T ι (File s G ι C)} {π : Input n ι} {M : FiniteMenu.Global n}
    {u : Desk T G ι C} {g : Ground n}
    (e : TrialAt M π.sample B s u) (b : ℕ) (E : Epoch g ι) (f : File s G ι C g)

def File.afterTest (π : Input n ι) (b t : ℕ) (ν : Resample.Law ι) (E : Epoch g ι)
    (K : FilterSweep.Control.Tick (target π) s f.prior ν E f.store)
    (h : (f.registers.visit t ν E).Good (target π) b) : File s G ι C g :=
  {f with registers := f.registers.mark (target π) b t ν E h
          store := K.store
          phase := .checking}

namespace testAgain
variable (hu : u.positive)
    (K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store)
    (h : (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)

local notation "d₀" => (f.afterTest π b u.data.past.time (u.rows hu) E K h)
local notation "q₀" => (testAgain e b E (fun _ _ => d₀) True True)

theorem swept (hc : Legal s π u) (hs : u.data.stage = .work g b E f)
    (ht : ¬ (countdown s (A.review s π).hn (A.review s π).rank).done u)
    (he : (testsAt M π.sample B s u hu).profitable s e)
    (hstop : ¬ K.continues) (hdrift : Program.Drift s π (File.view G ι C) u hu f)
    (hrec : ∀ l, (q₀).supports π u l →
      posted ((q₀).finish π u l) < s.p 63999968 → A.record ((q₀).finish π u l)) :
    Route A π M.target u hu q₀ := by
  refine ⟨correct e b E _ True True hu hc hs ht he hrec,
    instructions e b E f d₀ True True hu hs (fun _ => h) ?_,
    restarts e b E d₀ True True hu,?_,?_,fun _ a => False.elim a⟩
  · exact (f.registers.after_mark (target π) b u.data.past.time (u.rows hu) E
      (marking := True) trivial h).symm
  · have hr : FilterAccess.Reports (D := File.view G ι C) (u := u) (hu := hu)
        (π := π) (d := f) (q := q₀) K :=
      ⟨iff_of_true trivial (K.exited hstop).1, (K.exited hstop).1.symm, id⟩
    apply hr.done hs hstop
    intro l _
    rcases cases_finish e b E d₀ True True l with hj|hj
    · exact .inl fun _ _ _ _ he => by cases hj.symm.trans he
    · exact .inr ⟨d₀,hj,rfl,rfl,fun hm => by cases hm⟩
  · intro _ _ _ _ _ ha
    cases hs.symm.trans ha
    exact hdrift

end testAgain
end
end SFM.Prior.Control
