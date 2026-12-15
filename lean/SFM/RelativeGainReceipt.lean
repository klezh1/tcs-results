module
public import SFM.RelativeGainState
public import SFM.RelativeGainSweptRoute
public import SFM.SlabLocalRoute

/-!
# Record preservation on the two profitable test branches

The setup receipt already determines the sign vector. Subsequent tests
preserve a common reply, all old paid addresses, the unspent part of the
posted credit and the exclusion history. The two choices of registers
differ only in whether the current graph sweep also records a marking.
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

namespace Installation.Receipt

variable {t : ℕ} {J : Installation A s π t u g} {hu : u.positive}
    {data : J.Callback G hu M B} {l : Tape M.I B} {v : Desk T G ι C}
    {R : J.Data G hu} {r : Reply M.I}

theorem uniform (h : J.Receipt G hu M data l v R r) :
    Uniform (M.observation.exactProblem IsSubmodular) π.sample v :=
  ⟨r, fun i hi => (h.reply i hi).symm⟩

end Installation.Receipt

namespace testAgain

/-- The common portion of the local record, with arbitrary cache type. -/
structure Saved (M : FiniteMenu.Global n) (π : Input n ι) (u v : Desk T G ι C)
    (b : ℕ) (E : Epoch g ι) (d : File s G ι C g) : Prop where
  stage : v.data.stage = .work g b E d
  ready : d.registers.Ready (target π) b v.data.past.time
  positive : v.positive
  remembered : Remembered v
  uniform : Uniform (M.observation.exactProblem IsSubmodular) π.sample v
  paid : u.paid ⊆ v.paid
  previous : ∀ i, 0 < v.weight i → 0 < u.weight i
  later : u.data.past.time < v.data.past.time
  credit : ∀ c : ℝ, (u.paid.length : ℝ) + c ≤ posted u → (v.paid.length : ℝ) + c ≤ posted v

section
variable (d : File s G ι C g) (mark sweep : Prop) (l : Tape M.I B)
local notation "a₀" => (testAgain e b E (fun _ _ => d) mark sweep)
local notation "v₀" => (Proposal.finish a₀ π u l)

theorem saved (hs : u.data.stage = .work g b E f) (hm : Remembered u)
    (hr : Uniform (M.observation.exactProblem IsSubmodular) π.sample u)
    (hl : (a₀).supports π u l) (hp : posted v₀ < s.p 63999968)
    (hd : ∀ t, u.data.past.time < t → d.registers.Ready (target π) b t) :
    Saved M π u v₀ b E d := by
  have htime := (a₀).later π u l hl
  refine ⟨?_,hd _ htime,hl.2,remembered e b E _ mark sweep l hs hm,(a₀).uniform π u l hr,
    (a₀).paid_subset π u l,(a₀).prior_row π u l,htime,?_⟩
  · rw [post] at hp
    rw [branch,ite_eq_left hp]
  · intro c hc
    have hw := Nat.cast_le (α := ℝ) |>.mpr (paid e b E (fun _ _ => d) mark sweep l hl)
    rw [Nat.cast_add] at hw
    rw [post]
    exact (add_le_add_left hw c).trans ((add_right_comm _ _ _).trans_le (add_le_add_left hc _))

end

variable (hu : u.positive)

section
local notation "d₀" => (f.ordinary π b u.data.past.time (u.rows hu))
local notation "q₀" => (testAgain e b E (fun _ _ => d₀) False False)

theorem early_saved (hs : u.data.stage = .work g b E f) (hm : Remembered u)
    (hr : Uniform (M.observation.exactProblem IsSubmodular) π.sample u)
    (hd : f.registers.Ready (target π) b u.data.past.time)
    (l : Tape M.I B) (hl : (q₀).supports π u l)
    (hp : posted ((q₀).finish π u l) < s.p 63999968) :
    Saved M π u ((q₀).finish π u l) b E d₀ :=
  saved e b E f d₀ False False l hs hm hr hl hp fun _ ht =>
    f.registers.ready_ordinary (target π) (u.rows hu) hd ht

end

variable (K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store)
    (h : (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)
local notation "d₀" => (f.afterTest π b u.data.past.time (u.rows hu) E K h)
local notation "q₀" => (testAgain e b E (fun _ _ => d₀) True True)

theorem swept_saved (hs : u.data.stage = .work g b E f) (hm : Remembered u)
    (hr : Uniform (M.observation.exactProblem IsSubmodular) π.sample u)
    (hd : f.registers.Ready (target π) b u.data.past.time)
    (l : Tape M.I B) (hl : (q₀).supports π u l)
    (hp : posted ((q₀).finish π u l) < s.p 63999968) :
    Saved M π u ((q₀).finish π u l) b E d₀ :=
  saved e b E f d₀ True True l hs hm hr hl hp fun _ ht =>
    f.registers.ready_mark (target π) (u.rows hu) E hd ht h

end testAgain
end
end SFM.Prior.Control
