module

public import SFM.PriorStationDecision

/-!
# Combining paid records

The contents of a cache can be certified by witnesses common to all
surviving rows. Such witnesses need not be encoded in the type of the
controller. Direct address lists will be concatenated before the
randomized calibration. An unchanged visit must support its decision
without any additional address.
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

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

structure Part (T : ℕ) (G : Grid s n) (ι : Type) [Fintype ι] (C : Ground n → Type) where
  paid : ∀ {g : Ground n}, Desk T G ι C → ℕ → Epoch g ι → File s G ι C g → Prop
  empty : ∀ {g : Ground n} {u : Desk T G ι C} {b : ℕ} {E : Epoch g ι} {f : File s G ι C g},
    f.registers.watch = none → f.registers.latest = none → paid u b E f
  extend : ∀ {g : Ground n} {u v : Desk T G ι C} {b : ℕ} {E E' : Epoch g ι}
    {f d : File s G ι C g}, paid u b E f →
    d.widths = f.widths → d.prior = f.prior →
    d.registers.latest = f.registers.latest → d.registers.watch = f.registers.watch →
    d.registers.frozen.old = f.registers.frozen.old →
    (∀ i, E'.keep i → E.keep i) → u.paid ⊆ v.paid →
    (∀ i, 0 < v.weight i → 0 < u.weight i) → paid v b E' d

namespace Part
variable (A P : Part T G ι C)

def pair : Part T G ι C where
  paid u b E f := A.paid u b E f ∧ P.paid u b E f
  empty hw hl := ⟨A.empty hw hl,P.empty hw hl⟩
  extend h a b c d e g i j := ⟨A.extend h.1 a b c d e g i j,P.extend h.2 a b c d e g i j⟩

def inventory : Inventory T G ι C where
  holds u b E f := f.cache ≠ none → A.paid u b E f
  empty _ _ _ _ h hh := (hh h).elim
  preserve h he a b c d e k i j h' :=
    A.extend (h fun hf => h' (he.trans hf)) a b c d e k i j

theorem extract (w : Work A.inventory M π u b E f) : A.paid u b E f := by
  by_cases h : f.cache = none
  · exact A.empty (w.watch.mp h) (w.ready.empty.mpr (w.watch.mp h))
  · exact w.known h

end Part

namespace Station
variable (R : Station L M π hn t u hu b E f K)

def budget (π : Input n ι) (u : Desk T G ι C) (hu : u.positive) (b : ℕ)
    (E : Epoch g ι) (f : File s G ι C g) :=
  Refresh.fee π b u.data.past.time (u.rows hu) E f + Refresh.reserved f

abbrev nextFile := f.afterTest π b u.data.past.time (u.rows hu) E K R.center.checked

/-- A deterministic purchase for a single part of the next inventory. -/
structure Purchase (A : Part T G ι C) (k : ℝ) (l : List (SetAt n)) : Prop where
  cost : (l.length : ℝ) ≤ k * budget π u hu b E f
  pays : ∀ {v : Desk T G ι C}, u.paid ⊆ v.paid → l ⊆ v.paid →
    (∀ i, 0 < v.weight i → 0 < u.weight i) → A.paid v b E R.nextFile

def Buys (A : Part T G ι C) (k : ℝ) := ∃ l, R.Purchase A k l

end Station
end
end SFM.Prior.Control
