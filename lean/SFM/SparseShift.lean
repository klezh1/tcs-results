module
public import SFM.SparseBatchRows
public import SFM.SparseReflect

/-!
# Costs of the translated masks in each local minor

Reversing the negative chain preserves the expectation exactly. This
applies both to a common phase chosen in advance and to the fresh
phase chosen after the sparse support is installed.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Widths SlabSlack Parity
noncomputable section

variable {ι Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z]
  {q : ι → ℝ} {m : ℕ} {R : ℝ} {p : Fin 2} {u : Rows m} {f : Finset ι → ℝ}
  {z : Z → ι → ℝ} {r N : ℕ} {a δ U : ℝ}

def shiftBill (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ) (f : Finset ι → ℝ)
    (y : Region R p u q → ℝ) (z : Z → ι → ℝ) (N : ℕ) (a δ U : ℝ) (j : Fin r) :=
  U * CountSort.energy (masks N (midpoint a δ U) U (q ∘ labels R p u q)
    (adjusted a δ U j (fun k => z k ∘ labels R p u q))) (restricted R p u q f) y

namespace Batch

variable (B : Batch r N a δ U q z)
  {y : Region R p u q → ℝ} (hy : IsBase (restricted R p u q f) y)
  (hq : lovasz (restricted R p u q f) (q ∘ labels R p u q) =
     ∑ i, (q ∘ labels R p u q) i * y i)

include B hy

theorem shift_nn (j : Fin r) : 0 ≤ shiftBill R p u q f y z N a δ U j :=
  mul_nonneg B.positive.le (CountSort.energy_nonneg _ hy)

include hq

theorem shift_mean :
    (shifts B.phases).mean (shiftBill R p u q f y z N a δ U) ≤ rowWidth R p u q f z :=
  (reflected_mean B.phases B.pitch N a (q ∘ labels R p u q)
    (fun k => z k ∘ labels R p u q) (restricted R p u q f) y).trans_le (B.row_mean hy hq)

theorem shift_stored (t : ℕ) :
    (trials (shifts B.phases) t).mean (Stored.missing
      (shiftBill R p u q f y z N a δ U) (rowWidth R p u q f z)) ≤ (1/2:ℝ)^t :=
  Stored.tail (fun x _ => B.shift_nn hy x) (B.shift_mean hy hq) t

end Batch
end
end SFM.Sparse
