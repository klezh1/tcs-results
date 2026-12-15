module

public import SFM.FiniteMenuJoint
public import SFM.FiniteMenuStockSize
public import SFM.MeasuredSampleVisitGlobal

/-!
# One physical menu before all prior and posterior choices

The initial dictionary supplies the *inputs* of the signed correction.
We first fix its terminal height U using that dictionary, independently
of the final menu. Enlarging the final menu to include every ticket and
every terminal signature does not redefine the signed experiment.
-/

@[expose] public section
namespace SFM.FiniteMenu.Global
open Finset Parameters
open scoped Classical
noncomputable section

structure Covers (M : Global n) (U : ℕ) : Prop where
  sized : M.Sized
  packet : capacity n ≤ M.bound
  setup : PriceTransport.Model.Visit.height n ≤ M.bound
  signed : U ≤ M.bound
  constants : (stockAt n).numbers ⊆ M.numbers

def reserved (n U : ℕ) : Global n where
  limit := max (capacity n) (max (PriceTransport.Model.Visit.height n) U)
  coefficients := (stockAt n).numbers

def common (n U : ℕ) : Global n := (reserved n U).stock

theorem common_covers (n U : ℕ) : (common n U).Covers U := by
  have h : max (capacity n) (max (PriceTransport.Model.Visit.height n) U) ≤
      (common n U).bound :=
    (le_max_left (reserved n U).limit (ceiling n)).trans (reserved n U).fix.limit_le
  exact ⟨(reserved n U).sized_stock,(max_le_iff.mp h).1,
    (max_le_iff.mp (max_le_iff.mp h).2).1,(max_le_iff.mp (max_le_iff.mp h).2).2,
    fun _ ha => (common n U).coefficient (mem_union_left _ ha)⟩

theorem Covers.listed {n U : ℕ} {M : Global n} (h : M.Covers U) {x : ℝ}
    (hx : Listed (stockAt n).numbers x) : Listed M.numbers x := by
  obtain ⟨r,hr,he⟩ := hx
  exact ⟨r,h.constants hr,he⟩

end
end SFM.FiniteMenu.Global
