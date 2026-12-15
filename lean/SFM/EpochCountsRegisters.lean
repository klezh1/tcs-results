module

public import SFM.EpochCountsMemory

/-!
# The register transitions at one public boundary

A non-marking work visit advances only the ordinary support ledger.
At a marking visit the old and new laws are available locally, so the
same transition tells us exactly which low bundles have to be installed
and whether the watch must be reset.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale} {D : Grid s n}

structure Registers (s : Scale) {n : ℕ} (D : Grid s n) (ι : Type) [Fintype ι]
    (g : Ground n) where
  frozen : Frozen s D ι g
  latest : Option (MemoryAt s D ι g)
  watch : Option (MemoryAt s D ι g)

namespace Registers
variable (R : Registers s D ι g) (X : ι → SetAt n) (b t : ℕ) (ν : Law ι) (E : Epoch g ι)

def start (s : Scale) (D : Grid s n) (g : Ground n) (μ : Law ι) : Registers s D ι g :=
  ⟨Frozen.start s D g μ,none,none⟩

def ordinary : Registers s D ι g :=
  {R with frozen := R.frozen.ordinary X b t ν}

def visit : MemoryAt s D ι g := ⟨R.frozen,t,ν,E⟩

def installed := (R.visit t ν E).installed X b R.latest

def reset := (R.visit t ν E).reset X b R.watch

def price := if R.reset X b t ν E then (1:ℝ) else 0

def mark (h : (R.visit t ν E).Good X b) : Registers s D ι g :=
  let A := R.visit t ν E
  ⟨A.next X b h,some A,A.refresh X b R.watch⟩

/-- A local invariant independent of the control history. -/
structure Ready : Prop where
  opened : R.frozen.Open X
  valid : R.frozen.Valid t
  recent : ∀ A, R.latest = some A → A.Good X b ∧ A.base.μ = R.frozen.μ ∧ A.t < t ∧
    A.marks X b = R.frozen.old
  previous : ∀ W, R.watch = some W → W.Good X b ∧ W.base.μ = R.frozen.μ ∧ W.t < t ∧
    W.marks X b = R.frozen.old
  empty : R.latest = none ↔ R.watch = none

theorem ready_start {μ : Law ι} (h : (Frozen.start s D g μ).Open X) :
    (start s D g μ).Ready X b t :=
  ⟨h,Frozen.valid_start _ _,(fun _ he => nomatch he),(fun _ he => nomatch he),Iff.rfl⟩

variable {t b}
theorem ready_ordinary {u : ℕ} (h : R.Ready X b t) (hu : t < u) :
    (R.ordinary X b t ν).Ready X b u := by
  refine ⟨R.frozen.opened X b t ν h.opened,
    (R.frozen.ordinary X b t ν).valid_later (R.frozen.valid_ordinary X h.valid b ν) hu,?_,?_,
    h.empty⟩
  · intro A he
    obtain ⟨ha,hm,ht,hh⟩ := h.recent A he
    exact ⟨ha,hm,ht.trans hu,hh⟩
  · intro W he
    obtain ⟨hw,hm,ht,hh⟩ := h.previous W he
    exact ⟨hw,hm,ht.trans hu,hh⟩

theorem ready_mark {u : ℕ} (h : R.Ready X b t) (hu : t < u)
    (ha : (R.visit t ν E).Good X b) :
    (R.mark X b t ν E ha).Ready X b u := by
  let A := R.visit t ν E
  have hh : A.marks X b = (R.mark X b t ν E ha).frozen.old := A.marks_eq X b ha
  refine ⟨R.frozen.marked X b t ν E.keep ha.opened ha.live,
    (A.next X b ha).valid_later (R.frozen.valid_mark X b t ν E.keep ha.opened ha.live) hu,?_,?_,?_⟩
  · intro W hw
    change some A = some W at hw
    cases hw
    exact ⟨ha,rfl,hu,hh⟩
  · intro W hw
    change A.refresh X b R.watch = some W at hw
    unfold MemoryAt.refresh at hw
    split at hw
    · cases hw
      exact ⟨ha,rfl,hu,hh⟩
    · next hr =>
      obtain ⟨hw',hm,ht,_⟩ := h.previous W hw
      have hv : A.Unchanged X b W := by
        rw [hw,A.reset_iff] at hr
        exact not_not.mp hr
      exact ⟨hw',hm,ht.trans hu,hv.marks.trans hh⟩
  · change some A = none ↔ A.refresh X b R.watch = none
    refine ⟨(fun he => nomatch he),fun he => ?_⟩
    unfold MemoryAt.refresh at he
    split at he
    · contradiction
    · next hr => exact (hr (he.symm ▸ A.reset_first X b)).elim

end Registers
end
end SFM.Prior.Control
