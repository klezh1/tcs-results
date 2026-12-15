module
public import SFM.PriorStationDecision

/-!
# Which measurements remain valid at an uncharged visit?

A zero charge leaves the watch fixed. A low slot whose new bundle is
nonempty must have held exactly this bundle on the preceding visit.
This allows old receipts to be used even though the latest visit now
has a different time and posterior.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)

theorem MemoryAt.no_purchase (A : MemoryAt s G ι g) (X : ι → SetAt n)
    (b : ℕ) (last : Option (MemoryAt s G ι g)) (hz : A.installed X b last = 0)
    (w : MemoryAt.Position G g) (hl : G.radius w.1 ≤ s.p (-960000)) :
    A.piece X b w = MemoryAt.prior X b last w ∨ A.piece X b w = ∅ := by
  unfold MemoryAt.installed at hz
  rw [sum_eq_zero_iff_of_nonneg] at hz
  · by_cases hp : A.piece X b w = MemoryAt.prior X b last w
    · exact .inl hp
    · have h := hz w (mem_filter.mpr ⟨mem_univ _,hl⟩)
      exact .inr (by simpa [hp] using h)
  · intro _ _
    split
    · exact le_rfl
    · exact Nat.cast_nonneg _

namespace Station
local notation "A₀" => f.registers.visit u.data.past.time (u.rows hu) E
local notation "d₀" => f.afterTest π b u.data.past.time (u.rows hu) E K R.center.checked

structure Reused (W Y : MemoryAt s G ι g) : Prop where
  cache : f.cache ≠ none
  watch : f.registers.watch = some W
  latest : f.registers.latest = some Y
  unchanged : (A₀).Unchanged (target π) b W
  low : ∀ w : MemoryAt.Position G g, G.radius w.1 ≤ s.p (-960000) →
    (A₀).piece (target π) b w = Y.piece (target π) b w ∨
    (A₀).piece (target π) b w = ∅
  marks : (d₀).registers.frozen.old = f.registers.frozen.old
  retained : (d₀).registers.watch = f.registers.watch
  updated : (d₀).registers.latest = some (A₀)

theorem reused (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) :
    ∃ W Y, R.Reused W Y := by
  have hz := Refresh.inactive _ _ _ _ _ _ ha
  have hw : f.registers.watch ≠ none := fun h => ha (Refresh.starts _ _ _ _ _ _ h)
  obtain ⟨W,hW⟩ := Option.ne_none_iff_exists'.mp hw
  obtain ⟨Y,hY⟩ := Option.ne_none_iff_exists'.mp (mt R.work.ready.empty.mp hw)
  have hr : ¬(A₀).reset (target π) b f.registers.watch := hz.2
  have hv : (A₀).Unchanged (target π) b W := by
    rw [hW,MemoryAt.reset_iff] at hr
    exact not_not.mp hr
  refine ⟨W,Y,mt R.work.watch.mp hw,hW,hY,hv,?_,?_,?_,rfl⟩
  · intro w hl
    have h := (A₀).no_purchase (target π) b f.registers.latest hz.1 w hl
    rw [hY] at h
    exact h
  · exact ((A₀).marks_eq (target π) b R.center.checked).symm.trans
      (hv.marks.symm.trans (R.work.ready.previous W hW).2.2.2)
  · exact ite_eq_right hr

end Station
end
end SFM.Prior.Control
