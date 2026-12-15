module

public import SFM.FilterBoardTick
public import SFM.PriorFile
public import SFM.EpochCountsRestart

/-!
# One continuing step on the physical work desk

An administrative tick carries the current merge or sweep on its
proposal. It advances ordinary registrations, while the birth prior
and paid data remain unchanged. Every positive completion witnesses
the same new work stage and has strictly smaller cleanup rank.
-/

@[expose] public section
namespace SFM.Prior.Control.File
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {I J B : Type} [Fintype B] {M : Kernels.Menu (SetAt n) I J}
    (u : Desk T G ι C) (hu : u.positive) (π : Input n ι) (b : ℕ)
    (E : Epoch g ι) (f : File s G ι C g)
    (K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store)

def resume : Proposal T ι B (File s G ι C) M :=
  {jump u (.work g b K.epoch (f.cleanup π b u.data.past.time (u.rows hu) E K)) with
   sweeping := K.sweep
   merging := K.move}

theorem resume_silent :
    Silent u (.work g b K.epoch (f.cleanup π b u.data.past.time (u.rows hu) E K))
      (resume (B := B) (M := M) u hu π b E f K) :=
  ⟨rfl,⟨rfl,rfl,rfl⟩,id,fun _ _ => id⟩

theorem cleanup_checked :
    ¬(f.cleanup π b u.data.past.time (u.rows hu) E K).pending := by
  simp only [pending,cleanup]
  split <;> simp

theorem cleanup_due :
    (f.cleanup π b u.data.past.time (u.rows hu) E K).due ↔ K.move ≠ none := by
  simp only [due,cleanup]
  split <;> simp_all

variable {u hu π b E f K} {l : Tape I B} {v : Desk T G ι C}
    (hs : u.data.stage = .work g b E f)
    (hd : Unchanged u v (.work g b K.epoch (f.cleanup π b u.data.past.time (u.rows hu) E K)))

include hd in
theorem cleanup_fresh (hv : v.positive)
    (ha : ¬f.registers.aged (target π) (u.rows hu)) :
    ¬(f.cleanup π b u.data.past.time (u.rows hu) E K).registers.aged (target π) (v.rows hv) := by
  rw [hd.rows hu hv]
  exact ha

include hd in
theorem cleanup_separated (hv : v.positive) {r : ℝ}
    (ha : g.Separated (distance (u.rows hu) (target π)) r) :
    g.Separated (distance (v.rows hv) (target π)) r := by
  rwa [hd.rows hu hv]

include hd hs in
theorem cleanup_drop (hv : v.positive) (hp : ¬f.pending) (hc : K.continues) :
    priority π v < priority π u := by
  rw [priority,priority,dite_eq_left hv,dite_eq_left hu,hs,hd.stage]
  simp only [hd.rows hu hv,ite_eq_right hp,ite_eq_right (cleanup_checked u hu π b E f K)]
  exact K.decrease hc

theorem resume_restart :
    Restart (records G ι C) π u hu (resume (B := B) (M := M) u hu π b E f K) := by
  apply Restart.stays
  intro w hw
  left
  simp [check,((resume_silent _ _ _ _ _ _ K).update hu hw).stage]

include hs in
theorem resume_instructions :
    Instructions (records G ι C) π u hu (resume (B := B) (M := M) u hu π b E f K) := by
  refine ⟨fun _ => ⟨le_rfl,le_rfl⟩, fun h => h.elim,?_,?_⟩
  · intro _ h
    cases hs.symm.trans h
  · intro _ _ _ _ h w hw _ _ hv
    cases hs.symm.trans h
    cases ((resume_silent _ _ _ _ _ _ K).update hu hw).stage.symm.trans hv
    exact (Registers.after_plain f.registers (target π) b u.data.past.time (u.rows hu) E
      (marking := (resume (B := B) (M := M) u hu π b E f K).marking) id).symm

include hs in
theorem resume_local {forecast : Desk T G ι C → ι → Prop} :
    (view G ι C).Local s π forecast u hu (resume (B := B) (M := M) u hu π b E f K) := by
  have hr : FilterAccess.Reports (D := view G ι C) (u := u) (hu := hu) (π := π)
      (d := f) (q := resume (B := B) (M := M) u hu π b E f K) K := ⟨Iff.rfl,rfl,id⟩
  exact hr.advance (d' := f.cleanup π b u.data.past.time (u.rows hu) E K) hs rfl rfl
    (fun h => (cleanup_checked u hu π b E f K h).elim)
    (cleanup_due u hu π b E f K).mpr (resume_silent _ _ _ _ _ _ K)

end
end SFM.Prior.Control.File
