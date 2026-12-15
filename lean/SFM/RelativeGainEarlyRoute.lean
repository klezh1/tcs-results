module
public import SFM.RelativeGainTesting
public import SFM.PriorRoute

/-!
# First-round information tests at a pending slab decision

An unsuccessful search for a quiet slab can reveal useful information
without removing any row from the epoch. The ordinary registers advance,
the filter graph stays fixed, and a fresh slab decision is made next.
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

namespace testAgain

section
variable (f' : File s G ι C g) (mark sweep : Prop) (hu : u.positive)
local notation "a₀" => (testAgain e b E (fun _ _ => f') mark sweep)

theorem cases_finish (l : Tape M.I B) :
    ((a₀).finish π u l).data.stage = .failed ∨
    ((a₀).finish π u l).data.stage = .work g b E f' := by
  rw [branch]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem restarts : Restart (File.records G ι C) π u hu a₀ := by
  apply Restart.stays
  intro l _
  rcases cases_finish e b E f' mark sweep l with h | h
  · exact .inr (by simp [stopped,h])
  · exact .inl (by simp [check,h])

theorem instructions (hs : u.data.stage = .work g b E f)
    (hm : mark → (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)
    (hf : f'.registers = f.registers.after (target π) b u.data.past.time (u.rows hu) E mark) :
    Instructions (File.records G ι C) π u hu a₀ := by
  refine ⟨fun _ => ⟨le_rfl,le_rfl⟩,?_,?_,?_⟩
  · intro h
    refine ⟨g,b,E,f,hs,hm h,?_,?_⟩
    · change 0 ≤ f.registers.installed (target π) b u.data.past.time (u.rows hu) E
      unfold Registers.installed MemoryAt.installed
      exact sum_nonneg fun _ _ => by split <;> simp
    · change 0 ≤ f.registers.price (target π) b u.data.past.time (u.rows hu) E
      unfold Registers.price
      split <;> simp
  · intro _ he
    cases hs.symm.trans he
  · intro g' b' E' d he l _ E'' d' hh
    cases hs.symm.trans he
    rcases cases_finish e b E f' mark sweep l with hj|hj
    · cases hj.symm.trans hh
    cases hj.symm.trans hh
    exact hf

end

variable (hu : u.positive)
local notation "d₀" => (f.ordinary π b u.data.past.time (u.rows hu))
local notation "q₀" => (testAgain e b E (fun _ _ => d₀) False False)

theorem route (hc : Legal s π u) (hs : u.data.stage = .work g b E f)
    (ht : ¬ (countdown s (A.review s π).hn (A.review s π).rank).done u)
    (he : (testsAt M π.sample B s u hu).profitable s e)
    (hp : f.pending)
    (hrec : ∀ l, (q₀).supports π u l →
      posted ((q₀).finish π u l) < s.p 63999968 → A.record ((q₀).finish π u l)) :
    Route A π M.target u hu q₀ := by
  refine ⟨correct e b E _ False False hu hc hs ht he hrec,
    instructions e b E f d₀ False False hu hs (fun h => h.elim) ?_,
    restarts e b E d₀ False False hu,?_,fun h => False.elim h,fun _ h => False.elim h⟩
  · exact (f.registers.after_plain (target π) b u.data.past.time (u.rows hu) E
      (marking := False) id).symm
  · have hn : ¬f.due := fun h => by cases (show f.phase = .sampling from hp).symm.trans h
    apply FilterAccess.unchanged hs hn ⟨id,rfl,id⟩
    intro l _
    rcases cases_finish e b E d₀ False False l with h|h
    · exact .inl fun _ _ _ _ he => by cases h.symm.trans he
    · exact .inr ⟨d₀,h,rfl,rfl,fun _ => hp⟩

end testAgain
end
end SFM.Prior.Control
