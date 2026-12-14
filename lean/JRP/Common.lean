module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Finite definitions for the ordered selector lemma. Indices of the random
marks start at zero. All actual dates are positive integers.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

abbrev Seq := ℕ → ℕ
abbrev Rule := Finset ℕ → ℕ

def IsSel (q D : ℕ) (F : Rule) : Prop :=
  ∀ X : Finset ℕ, X ⊆ Icc 1 D → X.card = q →
    (∃ x ∈ X, x ≤ F X) ∧ ∃ x ∈ X, F X ≤ x

def Valid (m D : ℕ) (y : Seq) (r : ℕ) : Prop :=
  r ≤ D ∧ (∀ i < m, 1 ≤ y i ∧ y i < r) ∧ ∀ i j, i < j → j < m → y i < y j

def pref (y : Seq) (j : ℕ) : Finset ℕ := (range j).image y

def scores (q D : ℕ) (F : Rule) (y : Seq) (j u : ℕ) : Finset ℕ :=
  (((pref y j ∪ Icc u D).powersetCard q).image F).filter (fun z => z < u)

def inc (q D : ℕ) (F : Rule) (y : Seq) (j u : ℕ) : Finset ℕ :=
  scores q D F y (j+1) u \ scores q D F y j u

def hit (q D : ℕ) (F : Rule) (y : Seq) (j l u : ℕ) : Prop :=
  ∃ z ∈ inc q D F y j u, y (l-1) < z ∧ z ≤ y l

def ind (p : Prop) : ℕ := if p then 1 else 0

def box (n : ℕ) (w : Seq) : Finset Seq :=
  (univ : Finset ((i : Fin n) → Fin (w i.val))).image
    (fun v i => if h : i < n then (v ⟨i, h⟩).val else 0)

def widths (m : ℕ) (i : ℕ) : ℕ := 2 ^ (m - (i+1))
def us (m : ℕ) : Finset Seq := box m (widths m)
def vs (m B : ℕ) : Finset Seq := box (2^m+1) (fun i => B^i)
def dom (m B : ℕ) : ℕ := 2 * B^(2^m)
def expo (m : ℕ) (u : Seq) (i : ℕ) : ℕ :=
  2^m - 1 - ∑ j ∈ range i, (u j + 1)
def gap (B : ℕ) (v : Seq) (z : ℕ) : ℕ := B^z + v z
def terminal (m B : ℕ) (v : Seq) : ℕ := gap B v (2^m) + 1
def marks (m B : ℕ) (u v : Seq) (i : ℕ) : ℕ :=
  terminal m B v - gap B v (expo m u i)
def trials (m B : ℕ) : Finset (Seq × Seq) := us m ×ˢ vs m B

end
end JRP
