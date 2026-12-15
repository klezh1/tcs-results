module

public import SFM.Core
public import Mathlib.Data.Fintype.Card

/-!
# Submodular restrictions under permanent and conditional identifications

An original element is pinned to a bit or reads one of the remaining
labels. The expanded address is defined on every table, including when
the proposed identification is false for the designated minimizer.
Submodularity is unconditional. Optimality of a lifted answer is proved
only when the designated minimizer is represented by the restriction.

Deleting a label reduces the number of live labels by one and allows
either a pin or a merge. A successful check on a single pair gives an
explicit representative of the same minimizer on the smaller ground set.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*}

abbrev Labels (α β : Type*) := α → Bool ⊕ β

def selected (S : Finset β) : Bool ⊕ β → Prop
  | .inl b => b = true
  | .inr i => i ∈ S

def expand [Fintype α] (ρ : Labels α β) (S : Finset β) : Finset α :=
  univ.filter fun i => selected S (ρ i)

@[simp] theorem mem_expand [Fintype α] (ρ : Labels α β) (S : Finset β) (i : α) :
    i ∈ expand ρ S ↔ selected S (ρ i) := by
  simp [expand]

def original (α : Type*) : Labels α α := Sum.inr

@[simp] theorem expand_original [Fintype α] (S : Finset α) :
    expand (original α) S = S := by
  ext i
  simp [original, selected]

def compose (ρ : Labels α β) (τ : Labels β γ) : Labels α γ :=
  Sum.elim Sum.inl τ ∘ ρ

theorem expand_compose [Fintype α] [Fintype β]
    (ρ : Labels α β) (τ : Labels β γ) (S : Finset γ) :
    expand (compose ρ τ) S = expand ρ (expand τ S) := by
  ext i
  simp only [mem_expand, compose, Function.comp_apply]
  cases ρ i <;> simp [selected]

section Sets
variable [Fintype α] [DecidableEq α] [DecidableEq β]

theorem expand_union (ρ : Labels α β) (S T : Finset β) :
    expand ρ (S ∪ T) = expand ρ S ∪ expand ρ T := by
  ext i
  simp only [mem_union, mem_expand]
  cases ρ i <;> simp [selected]

theorem expand_inter (ρ : Labels α β) (S T : Finset β) :
    expand ρ (S ∩ T) = expand ρ S ∩ expand ρ T := by
  ext i
  simp only [mem_inter, mem_expand]
  cases ρ i <;> simp [selected]

end Sets

section Tables
variable [Fintype α] (ρ : Labels α β) {f : Finset α → ℝ}

/-- The normalization offset includes every pin to one. -/
def table (f : Finset α → ℝ) (S : Finset β) :=
  f (expand ρ S) - f (expand ρ ∅)

@[simp] theorem normalized (f : Finset α → ℝ) : table ρ f ∅ = 0 := sub_self _

theorem raw_submodular [DecidableEq α] [DecidableEq β] (hf : IsSubmodular f) :
    IsSubmodular (f ∘ expand ρ) := by
  intro S T
  simp only [Function.comp_apply, expand_union, expand_inter]
  exact hf _ _

theorem compose_table [Fintype β] (τ : Labels β γ) (f : Finset α → ℝ) :
    table (compose ρ τ) f = table τ (table ρ f) := by
  funext S
  simp only [table, expand_compose]
  ring

theorem submodular [DecidableEq α] [DecidableEq β] (hf : IsSubmodular f) :
    IsSubmodular (table ρ f) := by
  intro S T
  simp only [table, expand_union, expand_inter]
  linarith only [hf (expand ρ S) (expand ρ T)]

def Retains (X : Finset α) : Prop := ∃ S, expand ρ S = X

theorem retains_original (X : Finset α) : Retains (original α) X :=
  ⟨X, expand_original X⟩

theorem project_minimum {X : Finset α} (hx : IsMinimizer f X)
    {S : Finset β} (hs : expand ρ S = X) : IsMinimizer (table ρ f) S := by
  intro T
  rw [table, table, hs]
  linarith only [hx (expand ρ T)]

theorem lift_minimum {X : Finset α} (hx : IsMinimizer f X) (hk : Retains ρ X)
    {S : Finset β} (hs : IsMinimizer (table ρ f) S) : IsMinimizer f (expand ρ S) := by
  obtain ⟨T, ht⟩ := hk
  have h := hs T
  rw [table, table, ht] at h
  intro A
  linarith only [h, hx A]

/-- When all labels have been fixed there is a single possible answer. -/
theorem fixed_minimum [IsEmpty β] {X : Finset α} (hx : IsMinimizer f X)
    (hk : Retains ρ X) : IsMinimizer f (expand ρ ∅) := by
  apply lift_minimum ρ hx hk
  intro T
  rw [Subsingleton.elim T ∅]

/-- An incumbent may be outside the current restriction. -/
theorem incumbent {X Z : Finset α} (hx : IsMinimizer f X) {S : Finset β}
    (hs : expand ρ S = X) (he : f Z - f (expand ρ ∅) = table ρ f S) :
    IsMinimizer f Z := by
  rw [table, hs] at he
  exact fun A => (sub_left_inj.mp he).le.trans (hx A)

end Tables

section Groups

/-- Realize a fixed prefix and disjoint groups of original elements.
An element already in the prefix is included independently of its group. -/
def fromGroups (P : Finset α) (A : β → Finset α) : Labels α β :=
  fun i => if i ∈ P then .inl true else
    if h : ∃ j, i ∈ A j then .inr h.choose else .inl false

variable [Fintype α] [DecidableEq α]

theorem expand_groups (P : Finset α) (A : β → Finset α)
    (hd : ∀ j k, j ≠ k → Disjoint (A j) (A k)) (S : Finset β) :
    expand (fromGroups P A) S = P ∪ S.biUnion A := by
  ext i
  rw [mem_expand, mem_union, mem_biUnion]
  by_cases hi : i ∈ P
  · simp [fromGroups, hi, selected]
  by_cases h : ∃ j, i ∈ A j
  · simp only [fromGroups, hi, h, dite_eq_left, selected, false_or]
    constructor
    · exact fun hj => ⟨_, hj, h.choose_spec⟩
    · rintro ⟨j, hj, hij⟩
      have he : h.choose = j := by
        by_contra hne
        exact disjoint_left.mp (hd _ _ hne) h.choose_spec hij
      exact he.symm ▸ hj
  · have he (j : β) : i ∉ A j := fun hij => h ⟨j, hij⟩
    simp [fromGroups, hi, he, selected]

theorem table_groups (P : Finset α) (A : β → Finset α)
    (hd : ∀ j k, j ≠ k → Disjoint (A j) (A k)) (f : Finset α → ℝ) :
    table (fromGroups P A) f = fun S : Finset β => f (P ∪ S.biUnion A) - f P := by
  funext S
  simp [table, expand_groups P A hd]

theorem group_submodular [DecidableEq β] (P : Finset α) (A : β → Finset α)
    (hd : ∀ j k, j ≠ k → Disjoint (A j) (A k)) {f : Finset α → ℝ} (hf : IsSubmodular f) :
    IsSubmodular (fun S : Finset β => f (P ∪ S.biUnion A) - f P) := by
  rw [← table_groups P A hd]
  exact submodular _ hf

end Groups

section Drop
variable [DecidableEq β]

abbrev Rest (i : β) := {j : β // j ≠ i}

def drop (i : β) (v : Bool ⊕ Rest i) : Labels β (Rest i) :=
  fun j => if h : j = i then v else .inr ⟨j, h⟩

def forget (i : β) (S : Finset β) : Finset (Rest i) := S.subtype (· ≠ i)

/-- The designated label agrees with the constant or label that replaces it. -/
def Check (i : β) (v : Bool ⊕ Rest i) (S : Finset β) : Prop :=
  i ∈ S ↔ selected (forget i S) v

theorem check_pin (i : β) (b : Bool) (S : Finset β) :
    Check i (.inl b) S ↔ (i ∈ S ↔ b = true) := Iff.rfl

theorem check_merge (i : β) (j : Rest i) (S : Finset β) :
    Check i (.inr j) S ↔ (i ∈ S ↔ j.val ∈ S) := by
  simp [Check, selected, forget]

variable [Fintype β]

theorem expand_drop {i : β} {v : Bool ⊕ Rest i} {S : Finset β} (h : Check i v S) :
    expand (drop i v) (forget i S) = S := by
  ext j
  rw [mem_expand]
  by_cases hj : j = i
  · subst j
    rw [drop, dite_eq_left rfl]
    exact h.symm
  · simp [drop, hj, selected, forget]

theorem checked [Fintype α] {ρ : Labels α β} {i : β} {v : Bool ⊕ Rest i}
    {X : Finset α} {S : Finset β} (hs : expand ρ S = X) (h : Check i v S) :
    expand (compose ρ (drop i v)) (forget i S) = X := by
  rw [expand_compose, expand_drop h, hs]

theorem fewer (i : β) : Fintype.card (Rest i) + 1 = Fintype.card β := by
  have he : (univ : Finset (Rest i)) = forget i univ := by
    ext x
    simp [forget]
  rw [← card_univ, he, forget, card_subtype]
  have hf : (univ.filter (· ≠ i)) = univ.erase i := by
    ext j
    simp
  rw [hf, card_erase_add_one (mem_univ i), card_univ]

end Drop
end
end SFM.RestrictionAudit
