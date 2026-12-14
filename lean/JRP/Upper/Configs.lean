module

public import JRP.Upper.Defs

/-!
A rational configuration plan is a finite list of nonnegative order
weights, with repetitions permitted. There is no restriction on the
number of orders at any one date.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {T : ℕ} {lo hi : ι → ℕ} {A : Finset ι}

structure Plan (T : ℕ) (A : Finset ι) (lo hi : ι → ℕ) where
  indices : Finset ℕ
  W : ℕ → Finset ι
  date : ℕ → ℕ
  val : ℕ → ℚ
  nonneg : ∀ j ∈ indices, 0 ≤ val j
  valid : ∀ j ∈ indices, date j < T
  legal : ∀ j ∈ indices, ∀ i ∈ W j, i ∈ A ∧ lo i ≤ date j ∧ date j ≤ hi i
  cover : ∀ i ∈ A, 1 ≤ ∑ j ∈ indices with i ∈ W j, val j

def payLP (f : Finset ι → ℚ) (P : Plan T A lo hi) : ℚ :=
  ∑ j ∈ P.indices, P.val j * f (P.W j)

def payInt (T : ℕ) (f : Finset ι → ℚ) (A : Finset ι) (z : ι → ℕ) : ℚ :=
  ∑ t ∈ range T, f (crew A z t)

def units (P : Plan T A lo hi) (a : ℕ → ℕ) (t : ℕ) : Vec ι :=
  fun i => ∑ j ∈ P.indices, if P.date j = t ∧ i ∈ P.W j then a j else 0

structure RatOK [DecidableEq ι] (f : Finset ι → ℚ) : Prop where
  nil : f ∅ = 0
  mono : ∀ ⦃S U⦄, S ⊆ U → f S ≤ f U
  sub : ∀ S U, f (S ∪ U) + f (S ∩ U) ≤ f S + f U

def ordDay (R : Finset ℕ) (t : ℕ) : ℕ := (R.filter (fun r => r ≤ t)).card - 1
def actual (R : Finset ℕ) (k : ℕ) : ℕ :=
  (R.filter (fun r => ordDay R r ≤ k)).sup id

def press (T : ℕ) (R : Finset ℕ) (x : Table ι) : Table ι :=
  fun k i => ∑ t ∈ range T, if ordDay R t = k then x t i else 0

def trim (K : ℕ) (x : Table ι) : Table ι :=
  fun t i => min (x t i) (K - total t x i)

end
end JRP.Upper
