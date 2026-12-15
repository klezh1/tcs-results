module

public import SFM.PriorPart
public import SFM.SlabLocalCutPersist

/-!
# The deterministic cut contribution

Charge each newly needed threshold exactly once, using the reserve at
initialization and the reset fee at later visits. The explicit list lets
other deterministic purchases use the newly paid thresholds as well.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Scale}

def cutPart (T : ℕ) (G : Grid s n) (C : Ground n → Type) (π : Input n ι) :
    Part T G ι C where
  paid u b _ f := f.CutsPaid π b u
  empty hw _ := File.CutsPaid.empty hw
  extend h _ _ _ hw _ _ hp _ := File.CutsPaid.transfer h hw hp

namespace Station
variable {T b t : ℕ} {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    {L : Inventory T G ι C} (R : Station L M π hn t u hu b E f K)

theorem purchase_cuts (h : f.CutsPaid π b u) :
    R.Purchase (cutPart T G C π) (1/32) R.center.cutReads where
  cost := by
    refine (R.cut_price h).trans ?_
    rw [budget,Refresh.fee]
    have h₁ : 0 ≤ s.p 1 * f.registers.installed (target π) b u.data.past.time (u.rows hu) E := by
      obtain ⟨z,hz⟩ := f.registers.integer (target π) b u.data.past.time (u.rows hu) E
      rw [hz]
      exact mul_nonneg (s.nn _) (Nat.cast_nonneg _)
    have h₂ : 0 ≤ s.p 1 * s.p 24277718 *
        f.registers.price (target π) b u.data.past.time (u.rows hu) E := by
      apply mul_nonneg (mul_nonneg (s.nn _) (s.nn _))
      rw [Registers.price]
      split <;> norm_num
    linarith only [h₁,h₂]
  pays hp hl _ := R.center.updated_cuts rfl hl hp

theorem buy_cuts (h : f.CutsPaid π b u) : R.Buys (cutPart T G C π) (1/16) := by
  have p := R.purchase_cuts h
  refine ⟨_,?_,p.pays⟩
  linarith only [p.cost,Nat.cast_nonneg (α := ℝ) R.center.cutReads.length]

end Station
end
end SFM.Prior.Control
