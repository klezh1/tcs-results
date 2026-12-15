module

public import SFM.RelativeGainSlots
public import SFM.EpochCountsHigh

/-!
# All relevant sparse addresses at a completed station

Low slots and high slots have different payment rules. Their receipts
refer to the same current rows, so the partition disappears on lookup.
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

namespace SparseStock
variable (h : Large s n) {v : Desk T G ι C}

def part (G : Grid s n) (h : Large s n) (π : Input n ι)
    (T : ℕ) (C : Ground n → Type) : Part T G ι C :=
  (LowBook.sparse G h π T C).pair (High.part G h π T C)

theorem paid (hp : (part G h π T C).paid v b E R.nextFile)
    (w : MemoryAt.Position G g) : R.picture.slot h w ⊆ v.paid.toFinset := by
  rcases le_or_gt (G.radius w.1) (s.p (-960000)) with hl | hh
  · exact LowBook.slot_paid R h hp.1 w hl
  · exact High.slot_paid R h hp.2 w hh

theorem archived {A W : MemoryAt s G ι g}
    (hp : (part G h π T C).paid u b E f)
    (hW : f.registers.watch = some W) (hA : f.registers.latest = some A) :
    ∃ P : MemoryAt.View (target π) b A W, ∀ w : MemoryAt.Position G g,
      P.slot h w ⊆ u.paid.toFinset := by
  obtain ⟨P,lp⟩ := LowBook.slot_receipt h hp.1 hW hA
  obtain ⟨_,hp'⟩ := hp.2 W A hW hA
  refine ⟨P,fun w => ?_⟩
  rcases le_or_gt (G.radius w.1) (s.p (-960000)) with hl | hh
  · exact lp w hl
  · exact hp' w hh

end SparseStock
end
end SFM.Prior.Control
