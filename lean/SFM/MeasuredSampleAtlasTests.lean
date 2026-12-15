module

public import SFM.MeasuredSampleAtlasVector
public import SFM.RestrictionAuditSetupTables

/-!
# Prior-independent alarm predicates for installed banks

A record is checked against the benchmark of its measured minor.
The same family covers arbitrary installed phases, levels, quotient
label types and physical address maps. Only the public bound on the
number of live labels and the calibration parameters matter.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup

open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    {A : Model α β γ ι Z} {N n m L R k : ℕ} {h : History β}

/-- This catalogue does not depend on the model, its level count or its prior. -/
def bank (L R k m : ℕ) (β : Type) [Fintype β] :=
  conjunction (bundles L R k m β Model.targetOrder)

set_option maxHeartbeats 800000 in
theorem calibrated_mem {a : A.Book n} (hm : Fintype.card ι ≤ m)
    (ha : A.Stores n L R k h a) :
    (fun f => A.Calibrated n L f a) ∈ bundles L R k m β Model.targetOrder := by
  refine all_mem (I := Atlas.Index (A.front n)) (fun x f => (A.archive n x).Correct f (a x) L) ?_
  intro x
  let b := Atlas.raw (A.front n) x
  let t := Atlas.phase (A.front n) x
  have hs := ((A.front n).size_le t b).trans hm
  refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hs),?_⟩
  exact bin_correct L R k (p := A.archive n x) (ha x)

theorem bank_mem {a : A.Bank N} (hm : Fintype.card ι ≤ m)
    (ha : A.Banked N L R k h a) :
    (fun f => A.Accurate N L f a) ∈ bank L R k m β :=
  all_mem (fun i : Fin (N+1) => fun f => A.Calibrated i L f (a i))
    (fun i => calibrated_mem hm (ha i))

end
end SFM.RestrictionAudit.Setup
