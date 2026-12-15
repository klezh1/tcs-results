module

public import SFM.SlabLocalCertified
public import SFM.InformationCostExclusion
public import SFM.RelativeGainReceipt
public import SFM.FilterResumeRoute
public import SFM.FilterBirthLocal
public import SFM.PriorRouteIdle

/-!
# What is known between two installations

The ordinary posterior may lose rows. A conditional restriction may also
remove retained rows. Neither operation changes the measurements from
the last installation. The interface below isolates this fact from the
separate argument needed when a new set of measurements is purchased.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

/-- An inventory specifies what a paid cache certifies at a work visit. -/
structure Inventory (T : ℕ) (G : Grid s n) (ι : Type) [Fintype ι] (C : Ground n → Type) where
  holds : ∀ {g : Ground n}, Desk T G ι C → ℕ → Epoch g ι → File s G ι C g → Prop
  empty : ∀ {g : Ground n} (u : Desk T G ι C) b (E : Epoch g ι) (f : File s G ι C g),
    f.cache = none → holds u b E f
  preserve : ∀ {g : Ground n} {u v : Desk T G ι C} {b : ℕ} {E E' : Epoch g ι}
    {f d : File s G ι C g}, holds u b E f →
    d.cache = f.cache → d.widths = f.widths → d.prior = f.prior →
    d.registers.latest = f.registers.latest → d.registers.watch = f.registers.watch →
    d.registers.frozen.old = f.registers.frozen.old →
    (∀ i, E'.keep i → E.keep i) → u.paid ⊆ v.paid →
    (∀ i, 0 < v.weight i → 0 < u.weight i) → holds v b E' d

variable {L : Inventory T G ι C}

/-- The reservation is spent only on the first measurement batch. -/
def reserve (s : Scale) := 1/2 * s.p 1 * s.p 31999936

structure Work (L : Inventory T G ι C) (M : FiniteMenu.Global n) (π : Input n ι)
    (u : Desk T G ι C) (b : ℕ) (E : Epoch g ι) (f : File s G ι C g) : Prop where
  stage : u.data.stage = .work g b E f
  remembered : Remembered u
  uniform : Uniform (M.observation.exactProblem IsSubmodular) π.sample u
  ready : f.registers.Ready (target π) b u.data.past.time
  checked : f.Certified M π b u
  calibrated : FilterBirth.Valid (bits (target π)) Sum.inl s n f.prior
  supported : ∀ i, 0 < u.weight i → 0 < f.prior.p i
  screened : f.Screened π b E
  sampling : f.pending → E = Epoch.start g ι ∧ f.cache = none
  fresh : f.due → ∀ hu : u.positive,
    g.Separated (distance (u.rows hu) (target π)) (s.p (-32000032)) ∧
    ¬f.registers.aged (target π) (u.rows hu)
  credit : f.cache = none → (u.paid.length : ℝ) + reserve s ≤ posted u
  watch : f.cache = none ↔ f.registers.watch = none
  known : L.holds u b E f
  /-- Every change of representatives removes a free label. -/
  nested : ∀ W, f.registers.watch = some W →
    E.live = W.E.live ∨ E.live.size < W.E.live.size
  recent : ∀ Y, f.registers.latest = some Y →
    E.live = Y.E.live ∨ E.live.size < Y.E.live.size

namespace Inventory

def record (L : Inventory T G ι C) (M : FiniteMenu.Global n) (π : Input n ι)
    (u : Desk T G ι C) :=
  ∃ (g : Ground n) (b : ℕ) (E : Epoch g ι) (f : File s G ι C g), Work L M π u b E f

def task (L : Inventory T G ι C) (M : FiniteMenu.Global n) (π : Input n ι) (hn : 2 ≤ n) :
    Task T ι (File s G ι C) :=
  ⟨hn,priority π,L.record M π⟩

theorem work (hi : ((L.task M π hn).review s π).invariant s π t u)
    (hs : u.data.stage = .work g b E f) : Work L M π u b E f := by
  have hr := hi.1.2.2
  simp only [Task.review,hs] at hr
  obtain ⟨_,_,_,_,h⟩ := hr
  cases hs.symm.trans h.stage
  exact h

end Inventory

theorem Work.record (h : Work L M π u b E f) : L.record M π u :=
  ⟨_,_,_,_,h⟩

end
end SFM.Prior.Control
