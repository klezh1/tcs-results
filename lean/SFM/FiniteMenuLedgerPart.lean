module

public import SFM.FiniteMenuStationWords
public import SFM.FiniteMenuLedgerUse

/-!
# Comparison records in the two public registers

The verified ledger belongs to the current watch and the latest
reported visit. A restriction of the prior needs only a subset of
the recorded rows, and additional payments cannot invalidate it.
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
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
variable (h : Large s n)

def retainedRows (u : Desk T G ι C) (E : Epoch g ι) : Finset ι :=
  univ.filter fun i => 0 < u.weight i ∧ E.keep i

theorem retained_mem (i : ι) : i ∈ retainedRows u E ↔ 0 < u.weight i ∧ E.keep i := by
  simp [retainedRows]

namespace MemoryAt.View

variable {A W : MemoryAt s G ι g} (P : View (target π) b A W)

theorem size : Fintype.card (Fin A.E.live.size) ≤ n :=
  (Fintype.card_fin _).le.trans (A.E.live.size_le.trans g.size_le)

abbrev record (M : FiniteMenu.Global n) (m : List (SetAt n)) (S : Finset ι) :=
  (P.design h).Ledger P.projection.active M (fun i => (π.sample i).val)
    A.E.restriction.labels m S (P.strips h) h.split_rate.choose_spec.1
      (h.boost P.birth.card) (size (A := A))

end MemoryAt.View

structure Archive (G : Grid s n) (π : Input n ι) (M : FiniteMenu.Global n) (h : Large s n) where
  held : ∀ {g : Ground n} {b : ℕ} {A W : MemoryAt s G ι g},
    MemoryAt.View (target π) b A W → List (SetAt n) → Finset ι → Prop
  restrict : ∀ {g : Ground n} {b : ℕ} {A W : MemoryAt s G ι g}
    {P : MemoryAt.View (target π) b A W} {l m : List (SetAt n)} {S Z : Finset ι},
    held P l S → l ⊆ m → Z ⊆ S → held P m Z
  supplies : ∀ {g : Ground n} {b : ℕ} {A W : MemoryAt s G ι g}
    {P : MemoryAt.View (target π) b A W} {l : List (SetAt n)} {S : Finset ι},
    held P l S → P.record h M l S

namespace Archive
variable {h} (J : Archive G π M h)

def part (T : ℕ) (C : Ground n → Type) : Part T G ι C where
  paid u b E f :=
    ∀ W A, f.registers.watch = some W → f.registers.latest = some A →
      (retainedRows u E).Nonempty →
      ∃ P : MemoryAt.View (target π) b A W, J.held P u.paid (retainedRows u E)
  empty hw _ _ _ he := by cases hw.symm.trans he
  extend h _ _ hl hw _ hk hp hr W A hW hA live := by
    obtain ⟨i,hi⟩ := live
    have prev := (retained_mem i).mp hi
    obtain ⟨P,hP⟩ := h W A (hw.symm.trans hW) (hl.symm.trans hA)
      ⟨i,(retained_mem i).mpr ⟨hr i prev.1,hk i prev.2⟩⟩
    refine ⟨P,J.restrict hP hp ?_⟩
    intro j hj
    have hj' := (retained_mem j).mp hj
    exact (retained_mem j).mpr ⟨hr j hj'.1,hk j hj'.2⟩

theorem now :
    (J.part T C).paid v b E R.nextFile ↔
      ((retainedRows v E).Nonempty → J.held R.picture v.paid (retainedRows v E)) := by
  constructor
  · intro h hne
    obtain ⟨_,hp⟩ := h _ _ R.center.anchor.chosen rfl hne
    exact hp
  · intro h W A hW hA hne
    cases Option.some.inj (R.center.anchor.chosen.symm.trans hW)
    cases Option.some.inj hA
    exact ⟨R.picture,h hne⟩

theorem vacant (v : Desk T G ι C) (hv : ∀ i, 0 < v.weight i → ¬E.keep i) :
    (J.part T C).paid v b E R.nextFile := by
  apply (J.now R).mpr
  rintro ⟨i,hi⟩
  exact (hv i ((retained_mem i).mp hi).1 ((retained_mem i).mp hi).2).elim

end Archive
end
end SFM.Prior.Control
