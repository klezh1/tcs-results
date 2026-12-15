module

public import SFM.FrozenBankStock
public import SFM.CenterUpdateView
public import SFM.SlabLocalCutPersist
public import SFM.PriorPart

/-!
# Physical primary reads stored for the current watch

The saved view witnesses how the measurements were obtained. It can be
replaced by any later view with the same watch. The live record needs
only the ordinary register and the set of paid addresses.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit InformationCost
open LiveProgress.Reset.Projection
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b t : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u v : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f d : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}
    {h : Large s n} {X : ι → SetAt n}

def MemoryAt.View.primary {A W : MemoryAt s G ι g} (P : MemoryAt.View X b A W)
    (h : Large s n) := primaryBank P.projection (P.design h) g.labels

def File.PrimaryPaid (f : File s G ι C g) (π : Input n ι) (h : Large s n)
    (b : ℕ) (u : Desk T G ι C) :=
  ∀ W, f.registers.watch = some W →
    ∃ (A : MemoryAt s G ι g) (P : MemoryAt.View (target π) b A W), P.primary h ⊆ u.paid.toFinset

theorem File.PrimaryPaid.empty (hw : f.registers.watch = none) : f.PrimaryPaid π h b u :=
  fun _ he ↦ by cases hw.symm.trans he

theorem File.PrimaryPaid.transfer (hp : f.PrimaryPaid π h b u)
    (hw : d.registers.watch = f.registers.watch) (hl : u.paid ⊆ v.paid) :
    d.PrimaryPaid π h b v := by
  intro W he
  obtain ⟨A,P,hP⟩ := hp W (hw.symm.trans he)
  exact ⟨A,P,fun _ hx ↦ List.mem_toFinset.mpr (hl (List.mem_toFinset.mp (hP hx)))⟩

def primaryPart (T : ℕ) (G : Grid s n) (C : Ground n → Type) (π : Input n ι) (h : Large s n) :
    Part T G ι C where
  paid u b _ f := f.PrimaryPaid π h b u
  empty hw _ := File.PrimaryPaid.empty hw
  extend h _ _ _ hw _ _ hl _ := File.PrimaryPaid.transfer h hw hl

namespace Station

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K) (h : Large s n)

def afterCuts := u.paid ++ R.center.cutReads

def primaryReads := Repair.fresh R.afterCuts (R.picture.primary h)

theorem prior_cuts : R.center.cuts ⊆ R.afterCuts.toFinset :=
  R.center.reads_pay (fun _ hx ↦ List.mem_append_right _ hx)
    (fun _ hx ↦ List.mem_append_left _ hx)

theorem primary_init :
    (R.primaryReads h).length ≤ (s.p 31999937 / 64 : ℝ) := by
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 64)]
  exact start R.picture.projection (R.picture.design h) g.labels h R.picture.count

theorem primary_paid {l : List (SetAt n)}
    (hp : u.paid ⊆ l) (hc : R.center.cutReads ⊆ l) (hr : R.primaryReads h ⊆ l) :
    R.picture.primary h ⊆ l.toFinset := by
  intro x hx
  apply List.mem_toFinset.mpr
  by_cases he : x ∈ R.afterCuts
  · rcases List.mem_append.mp he with h₁|h₂
    · exact hp h₁
    · exact hc h₂
  exact hr (Repair.mem_fresh.mpr ⟨hx,he⟩)

theorem after_primary {v : Desk T G ι C} (hp : R.picture.primary h ⊆ v.paid.toFinset) :
    R.nextFile.PrimaryPaid π h b v := by
  intro W hw
  have he : R.nextFile.registers.watch = some R.center.anchor.old := R.center.anchor.chosen
  obtain rfl := Option.some.inj (hw.symm.trans he)
  exact ⟨_,R.picture,hp⟩

end Station
end
end SFM.Prior.Control
