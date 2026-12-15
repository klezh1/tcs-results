module
public import SFM.SparseRows
public import SFM.SparseBatch
public import SFM.SparseStored

/-!
# Restricting stored and fresh masks to one enlargement

The common part of the pilot uses the same local base irrespective
of which sparse support will later be installed. Its low-energy event
can be fixed in advance of that choice.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Widths Lovasz Greedy SignBase SlabSlack Parity
noncomputable section

variable {ι Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z]
  {q : ι → ℝ} {m : ℕ} {R : ℝ} {p : Fin 2} {u : Rows m} {f : Finset ι → ℝ}
  {z : Z → ι → ℝ} {r N : ℕ} {a δ U : ℝ}

namespace Parity

/-- Any greedy maximizer in the restricted center suffices. -/
theorem maximizing (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ)
    (hf : IsSubmodular f) :
    ∃ y, IsBase (restricted R p u q f) y ∧
      lovasz (restricted R p u q f) (q ∘ labels R p u q) =
        ∑ i, (q ∘ labels R p u q) i * y i :=
  (lovasz_isGreatest_base (minor_submodular _ hf _) (minor_empty _ _ _) _).1

def maskBill (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ) (f : Finset ι → ℝ)
    (y : Region R p u q → ℝ) (z : Z → ι → ℝ) (N : ℕ) (a δ U : ℝ) (j : Fin r) :=
  U * CountSort.energy (masks N (first a δ j) U (q ∘ labels R p u q)
    (fun k => z k ∘ labels R p u q)) (restricted R p u q f) y

end Parity

namespace Batch

variable (B : Batch r N a δ U q z)
  {y : Region R p u q → ℝ} (hy : IsBase (restricted R p u q f) y)
  (hq : lovasz (restricted R p u q f) (q ∘ labels R p u q) =
     ∑ i, (q ∘ labels R p u q) i * y i)

include B hy

theorem row_nn (j : Fin r) : 0 ≤ maskBill R p u q f y z N a δ U j :=
  (B.restrict (labels R p u q)).nonneg hy j

include hq

theorem row_mean :
    (shifts B.phases).mean (maskBill R p u q f y z N a δ U) ≤ rowWidth R p u q f z :=
  (B.restrict (labels R p u q)).mean (minor_empty _ _ _) hy hq

/-- In particular this bound depends on no support-specific data. -/
theorem stored (t : ℕ) :
    (trials (shifts B.phases) t).mean (Stored.missing
      (maskBill R p u q f y z N a δ U) (rowWidth R p u q f z)) ≤ (1/2:ℝ)^t :=
  Stored.tail (fun x _ => B.row_nn hy x) (B.row_mean hy hq) t

end Batch

omit [Fintype Z] [Fintype ι] [DecidableEq ι] in
theorem same_signature (B : Batch r N a δ U q z)
    (A : Finset ι) (x y : A) (j : Fin r)
    (e : signature N (first a δ j) U (q ∘ Subtype.val : A → ℝ)
      (fun k => z k ∘ Subtype.val) x =
      signature N (first a δ j) U (q ∘ Subtype.val : A → ℝ)
      (fun k => z k ∘ Subtype.val) y) :
    Match U q z x.val y.val :=
  ⟨A,x.property,y.property,N,a,_,fun k => z k ∘ Subtype.val,fun _ _ _ => rfl,
    (B.restrict (Subtype.val : A → ι)).tracks j,e⟩

end
end SFM.Sparse
