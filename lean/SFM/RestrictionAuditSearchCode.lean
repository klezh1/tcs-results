module

public import SFM.RestrictionAuditSearchScore

/-!
# Enumerating and checking candidate lists

At positive depth a plan is either an immediate answer or a query
and a finite table of smaller plans. The code includes the rational
comparison menu, so the search needs no prior policy or menu bound.
-/

@[expose] public section
namespace SFM.ValueTree.Affine.Search
open Finset Kernels

section Plans
variable (Q A Y : Type)

def zeroEquiv : Transfer.Plan Q A Y 0 ≃ Y where
  toFun
    | .output y => y
  invFun := .output
  left_inv p := by cases p; rfl
  right_inv _ := rfl

def nextEquiv (d : ℕ) :
    Transfer.Plan Q A Y (d+1) ≃ Y ⊕ Q × (A → Transfer.Plan Q A Y d) where
  toFun
    | .output y => .inl y
    | .query q k => .inr (q,k)
  invFun
    | .inl y => .output y
    | .inr (q,k) => .query q k
  left_inv p := by cases p <;> rfl
  right_inv v := by rcases v with y|⟨q,k⟩ <;> rfl

variable [Encodable Q] [Encodable A] [Encodable Y] [Fintype A]

@[instance_reducible] def planCode : (d : ℕ) → Encodable (Transfer.Plan Q A Y d)
  | 0 => Encodable.ofEquiv Y (zeroEquiv Q A Y)
  | d+1 =>
    letI := planCode d
    Encodable.ofEquiv _ (nextEquiv Q A Y d)

end Plans

abbrev Code (α : Type) (d : ℕ) :=
  Σ F : Finset (Form (Finset α)), ℕ × List (Plan F (Finset α) d)

variable {α : Type} [Fintype α] [DecidableEq α] [Encodable α] {d : ℕ}

@[instance_reducible] def enumeration (α : Type) [Fintype α] [DecidableEq α] [Encodable α] (d : ℕ) :
    Encodable (Code α d) := by
  letI : ∀ F : Finset (Form (Finset α)), Encodable (Plan F (Finset α) d) :=
    fun F => planCode (Finset α) (Menu.Signs ↥F) (Finset α) d
  exact inferInstanceAs (Encodable (Σ F : Finset (Form (Finset α)), ℕ × List (Plan F (Finset α) d)))

def Passes (c : Code α d) : Prop :=
  c.2.2.length = 2^c.2.1 ∧
    ∀ u : Tag c.1, Test (clauses c.1 u) → 2 * c.2.2.length ≤ 3 * count c.1 u c.2.2

instance passesDecision (c : Code α d) : Decidable (Passes c) := by
  unfold Passes
  exact inferInstance

end SFM.ValueTree.Affine.Search
