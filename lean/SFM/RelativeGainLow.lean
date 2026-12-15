module

public import SFM.RelativeGainFree
public import SFM.PriorPart
public import SFM.CenterUpdateEarlier
public import SFM.EpochCountsPurchase

/-!
# Local receipts for low slots

The saved watch and latest marking visit determine a geometry. Every
low slot of that geometry carries its physical addresses in the paid
history. A free visit may remove some bundles, but every nonempty
bundle keeps exactly its former addresses.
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

abbrev LowBook (G : Grid s n) (ι : Type) [Fintype ι] :=
  ∀ {g : Ground n} {X : ι → SetAt n} {b : ℕ} {A W : MemoryAt s G ι g},
    MemoryAt.View X b A W → MemoryAt.Position G g → Finset (SetAt n)

namespace LowBook
variable (D : LowBook G ι) (X : ι → SetAt n)

/-- The hypotheses on a single slot. All costs count physical addresses. -/
structure Bounds : Prop where
  new : ∀ {g : Ground n} {X : ι → SetAt n} {b} {A W : MemoryAt s G ι g}
    (P : MemoryAt.View X b A W), A.Builds X b (D P) (1/16 * s.p 1)
  same : ∀ {g : Ground n} {X : ι → SetAt n} {b} {Y W A : MemoryAt s G ι g}
    (P : MemoryAt.View X b Y W) (Q : MemoryAt.View X b A W)
    (w : MemoryAt.Position G g), G.radius w.1 ≤ s.p (-960000) →
    Y.piece X b w = A.piece X b w → D P w = D Q w
  repair : ∀ {g : Ground n} {X : ι → SetAt n} {b} {Y W A Z : MemoryAt s G ι g}
    (P : MemoryAt.View X b Y W) (Q : MemoryAt.View X b A Z),
    Y.base.μ = A.base.μ → (Y.next X b P.ready).old ⊆ (A.next X b Q.ready).old →
    ∀ w : MemoryAt.Position G g, G.radius w.1 ≤ s.p (-960000) →
    Y.piece X b w = A.piece X b w → (((D Q w \ D P w).card) : ℝ) ≤ s.p 24277600

def receipt (l : List (SetAt n)) (b : ℕ) (J : Registers s G ι g) :=
  ∀ W Y, J.watch = some W → J.latest = some Y →
    ∃ P : MemoryAt.View X b Y W, ∀ w : MemoryAt.Position G g,
      G.radius w.1 ≤ s.p (-960000) → D P w ⊆ l.toFinset

def part (T : ℕ) (C : Ground n → Type) : Part T G ι C where
  paid u b _ f := D.receipt X u.paid b f.registers
  empty hw _ _ _ h := by cases hw.symm.trans h
  extend h _ _ hl hw _ _ hp _ W Y hW hY := by
    obtain ⟨P,hP⟩ := h W Y (hw.symm.trans hW) (hl.symm.trans hY)
    exact ⟨P,fun w hlow => (hP w hlow).trans
      (fun _ hi => List.mem_toFinset.mpr (hp (List.mem_toFinset.mp hi)))⟩

theorem now {v : Desk T G ι C} :
    (D.part (target π) T C).paid v b E R.nextFile ↔
    ∀ w : MemoryAt.Position G g, G.radius w.1 ≤ s.p (-960000) →
      D R.picture w ⊆ v.paid.toFinset := by
  constructor
  · intro h
    obtain ⟨_,hp⟩ := h _ _ R.center.anchor.chosen rfl
    exact hp
  · intro h W Y hW hY
    cases Option.some.inj (R.center.anchor.chosen.symm.trans hW)
    cases Option.some.inj hY
    exact ⟨R.picture,h⟩

theorem free (hd : D.Bounds) (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f)
    (hp : (D.part (target π) T C).paid u b E f) :
    (D.part (target π) T C).paid u b E R.nextFile := by
  obtain ⟨W,Y,h⟩ := R.reused ha
  have hw := R.center.anchor.quiet (fun hr => ha (.inr hr))
  obtain ⟨P,hP⟩ := hp _ _ hw h.latest
  apply (now R D).mpr
  intro w hl
  rcases h.low w hl with hs | he
  · rw [← hd.same P R.picture w hl hs.symm]
    exact hP w hl
  · rw [MemoryAt.free_empty _ _ _ _ (hd.new R.picture) w hl he]
    exact empty_subset _

theorem current (hd : D.Bounds)
    (R : Station (D.part (target π) T C).inventory M π hn t u hu b E f K)
    (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) :
    R.current :=
  fun _ => free R D hd ha ((D.part (target π) T C).extract R.work)

end LowBook
end
end SFM.Prior.Control
