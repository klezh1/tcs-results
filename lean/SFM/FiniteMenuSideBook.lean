module

public import SFM.FiniteMenuLedgerPart

/-!
# Additional receipts recorded with a comparison archive

The extra invariant is useful for storing certified shifts and
their common-only calibration in a changing sparse row.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
variable {n : ℕ} {ι : Type} [Fintype ι] {s : Scale}

structure SideBook (G : Grid s n) (π : Input n ι) (M : FiniteMenu.Global n) (h : Large s n) where
  held : ∀ {g : Ground n} {b : ℕ} {A W : MemoryAt s G ι g},
    MemoryAt.View (target π) b A W → List (SetAt n) → Finset ι → Prop
  restrict : ∀ {g : Ground n} {b : ℕ} {A W : MemoryAt s G ι g}
    {P : MemoryAt.View (target π) b A W} {l m : List (SetAt n)} {S Z : Finset ι},
    held P l S → l ⊆ m → Z ⊆ S → held P m Z

end
end SFM.Prior.Control
