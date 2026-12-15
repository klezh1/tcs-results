module

public import SFM.FilterResume
public import SFM.PriorRoute

/-!
# Routing a continuing cleanup tick

The surrounding work invariant may keep arbitrary measurement data.
After an administrative tick we need only preserve that invariant on
each supported word. The clock, the register transitions and both
graph checks are discharged independently of its contents.
-/

@[expose] public section
namespace SFM.Prior.Control.File
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {I J B : Type} [Fintype I] [Fintype B] {M : Kernels.Menu (SetAt n) I J}
    {u : Desk T G ι C} {hu : u.positive} {π : Input n ι} {b : ℕ}
    {E : Epoch g ι} {f : File s G ι C g}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    {hn : 2 ≤ n} {R : Desk T G ι C → Prop} {t : ℕ}
    (hi : ((Task.mk hn (priority π) R).review s π).invariant s π t u)
    (hs : u.data.stage = .work g b E f)
    (hp : ¬f.pending) (hc : K.continues)
    (update : ∀ l, (resume (B := B) (M := M) u hu π b E f K).supports π u l →
      Unchanged u ((resume (B := B) (M := M) u hu π b E f K).finish π u l)
        (.work g b K.epoch (f.cleanup π b u.data.past.time (u.rows hu) E K)) →
      R ((resume (B := B) (M := M) u hu π b E f K).finish π u l))

include hi hs hp hc update

theorem resume_correct :
    Correct ((Task.mk hn (priority π) R).review s π) s π u hu
      (resume (B := B) (M := M) u hu π b E f K) := by
  have he := (hi.1.2.1.work _ _ _ _ hs).2.2
  refine store_work hi hu hs (resume_silent u hu π b E f K) id (K.valid he) K.retained
    (priority_le π u hn) ?_
  intro l hl hd
  exact ⟨update l hl hd,cleanup_drop hs hd hl.2 hp hc⟩

theorem resume_route (K₀ : Finset (Kernels.Form (SetAt n)))
    (ha : ¬f.registers.aged (target π) (u.rows hu)) :
    Route (Task.mk hn (priority π) R) π K₀ u hu (resume (B := B) (M := M) u hu π b E f K) := by
  refine ⟨resume_correct hi hs hp hc update,resume_instructions hs,resume_restart,
    resume_local hs,?_,fun _ hf => hf.elim⟩
  intro _ _ _ _ _ he
  cases hs.symm.trans he
  exact not_not.mp ha

end
end SFM.Prior.Control.File
