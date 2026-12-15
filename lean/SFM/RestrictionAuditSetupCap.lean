module

public import SFM.RestrictionAuditModelLevel
public import SFM.RestrictionAuditSetupCase

/-!
# All permitted setup charges and tests before any prior

The dyadic charge depends on the number of levels, the integer scale
and the chosen mark at each level. Honor the same bounds for both
the setup catalogue and the signed-draw catalogue.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α β γ ι : Type}

def costs (D : Finset (MarkAtom β ι)) (m b : ℕ) : Finset (Table β → ℝ) :=
  (range (m+1)).biUnion fun N => (range (b+1)).biUnion fun B =>
    univ.image fun z : Fin (N+1) → ↥D =>
      PriceTransport.Mesh.charge (fun j => (z j).val.1) B

theorem charge_mem {D : Finset (MarkAtom β ι)} {m b N B : ℕ}
    {M : Fin (N+1) → Table β → ℝ} {v : Fin (N+1) → Goal β (Bucket.Mark ι)}
    (hn : N ≤ m) (hb : B ≤ b) (hv : ∀ i, (M i,v i) ∈ D) :
    PriceTransport.Mesh.charge M B ∈ costs D m b := by
  refine mem_biUnion.mpr ⟨N,mem_range.mpr (Nat.lt_succ_of_le hn),?_⟩
  refine mem_biUnion.mpr ⟨B,mem_range.mpr (Nat.lt_succ_of_le hb),?_⟩
  exact mem_image.mpr ⟨(fun i => ⟨(M i,v i),hv i⟩),mem_univ _,rfl⟩

variable [Fintype α] [DecidableEq α] [LinearOrder γ] (E : Finset (α ↪ γ))
    (P K L R k J m b : ℕ)

def model (β ι : Type) [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] :=
  stock (conjunction (bundles L R k (Fintype.card ι) β Model.targetOrder))
    (costs (MarkStock.level E P K L R k J β ι Model.targetOrder) m b)

end
end SFM.RestrictionAudit.Setup
