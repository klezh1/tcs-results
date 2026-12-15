module

public import SFM.EpochCountsSlotPrice
public import SFM.PriorPart

/-!
# High strip receipts at a live station

The two stored rows are part of the public registers. They suffice for
reading the addresses even after a cleanup or an observation has shrunk
the surviving set of prior rows.
-/

@[expose] public section
namespace SFM.Prior.Control.High
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K) (h : Large s n)

def receipt (h : Large s n) (X : ι → SetAt n) (l : List (SetAt n)) (b : ℕ)
    (J : Registers s G ι g) :=
  ∀ W Y, J.watch = some W → J.latest = some Y →
    ∃ P : MemoryAt.View X b Y W, ∀ w : MemoryAt.Position G g,
      s.p (-960000) < G.radius w.1 → P.slot h w ⊆ l.toFinset

def part (G : Grid s n) (h : Large s n) (π : Input n ι)
    (T : ℕ) (C : Ground n → Type) : Part T G ι C where
  paid u b _ f := receipt h (target π) u.paid b f.registers
  empty hw _ _ _ h' := by cases hw.symm.trans h'
  extend h' _ _ hl hw _ _ hp _ W Y hW hY := by
    obtain ⟨P,hP⟩ := h' W Y (hw.symm.trans hW) (hl.symm.trans hY)
    exact ⟨P,fun w hhigh => (hP w hhigh).trans
      (fun _ hi => List.mem_toFinset.mpr (hp (List.mem_toFinset.mp hi)))⟩

theorem now :
    (part G h π T C).paid v b E R.nextFile ↔
    ∀ w : MemoryAt.Position G g, s.p (-960000) < G.radius w.1 →
      R.picture.slot h w ⊆ v.paid.toFinset := by
  constructor
  · intro hx
    obtain ⟨_,hp⟩ := hx _ _ R.center.anchor.chosen rfl
    exact hp
  · intro hx W Y hW hY
    cases Option.some.inj (R.center.anchor.chosen.symm.trans hW)
    cases Option.some.inj hY
    exact ⟨R.picture,hx⟩

theorem slot_paid (hp : (part G h π T C).paid v b E R.nextFile)
    (w : MemoryAt.Position G g) (hw : s.p (-960000) < G.radius w.1) :
    R.picture.slot h w ⊆ v.paid.toFinset := (now R h).mp hp w hw

end
end SFM.Prior.Control.High
