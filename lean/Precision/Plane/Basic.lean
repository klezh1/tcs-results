module

public import Precision.Det

/-!
# Projective-plane blocks

Rows and columns receive labels in a common finite type. Entries between
different labels are zero. Each occupied label has v rows and v columns,
each of degree r, and each pair of distinct rows or columns with a common
label has exactly one common incidence.
-/

@[expose] public section
namespace Precision.Plane
open Finset Precision.Det
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι]

def Regular (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  (∀ i, degree A i = r) ∧ ∀ j, degree Aᵀ j = r

theorem Regular.transpose {A : Matrix ι ι ℝ} {r : ℝ} (hd : Regular A r) :
    Regular Aᵀ r := ⟨hd.2, hd.1⟩

def Gram [DecidableEq ι] (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  (A * Aᵀ - t r • (1 : Matrix ι ι ℝ))^2 =
    v r • (A * Aᵀ - t r • (1 : Matrix ι ι ℝ))

def RowClasses [DecidableEq ι] (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  ∃ c : ι → Finset ι,
    (∀ i, ((univ.filter fun k => c k = c i).card : ℝ) = v r) ∧
    ∀ i k, (A * Aᵀ) i k = (if i = k then t r else 0) + (if c i = c k then 1 else 0)

/-- A directly checkable disjoint union of plane incidence matrices.
The labels can be taken to be the sets of rows in the components. -/
def PlaneBlocks [DecidableEq ι] (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  Regular A r ∧ ∃ c d : ι → Finset ι,
    (∀ i, ((univ.filter fun k => c k = c i).card : ℝ) = v r) ∧
    (∀ j, ((univ.filter fun l => d l = d j).card : ℝ) = v r) ∧
    (∀ i j, A i j = 1 → c i = d j) ∧
    (∀ i k, i ≠ k → c i = c k → ∑ j, A i j * A k j = 1) ∧
    (∀ j l, j ≠ l → d j = d l → ∑ i, A i j * A i l = 1)

end
end Precision.Plane
