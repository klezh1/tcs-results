module

public import SFM.RelativeGainBuy
public import SFM.FiniteMenuSlot

/-!
# The sparse strip inventory on low slots

This part of the inventory stores no latent geometry and no extra
transcript. The address sets come from the two public registers.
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

namespace LowBook
variable (h : Large s n)

def slots (G : Grid s n) (ι : Type) [Fintype ι] (h : Large s n) : LowBook G ι :=
  fun P => P.slot h

def sparse (G : Grid s n) (h : Large s n) (π : Input n ι)
    (T : ℕ) (C : Ground n → Type) : Part T G ι C :=
  part (slots G ι h) (target π) T C

theorem slot_receipt {A W : MemoryAt s G ι g}
    (hp : (sparse G h π T C).paid u b E f)
    (hW : f.registers.watch = some W) (hA : f.registers.latest = some A) :
    ∃ P : MemoryAt.View (target π) b A W, ∀ w : MemoryAt.Position G g,
      G.radius w.1 ≤ s.p (-960000) → P.slot h w ⊆ u.paid.toFinset :=
  hp _ _ hW hA

theorem slot_paid {v : Desk T G ι C}
    (hp : (sparse G h π T C).paid v b E R.nextFile)
    (w : MemoryAt.Position G g) (hl : G.radius w.1 ≤ s.p (-960000)) :
    R.picture.slot h w ⊆ v.paid.toFinset :=
  (now R (slots G ι h)).mp hp w hl

end LowBook
end
end SFM.Prior.Control
