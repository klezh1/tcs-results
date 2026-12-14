module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
The value oracle is an arbitrary real table. Normalization and the presence of
a minimizer are separate from the submodular inequality. A base satisfies
every subset inequality and equality on the whole ground set.
-/

@[expose] public section

namespace SFM
open Finset

variable {α : Type*} [DecidableEq α]

def IsSubmodular (f : Finset α → ℝ) : Prop :=
  ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

def IsMinimizer (f : Finset α → ℝ) (X : Finset α) : Prop :=
  ∀ A, f X ≤ f A

def IsBase [Fintype α] (f : Finset α → ℝ) (g : α → ℝ) : Prop :=
  (∀ S : Finset α, ∑ i ∈ S, g i ≤ f S) ∧ (∑ i, g i) = f univ

end SFM
