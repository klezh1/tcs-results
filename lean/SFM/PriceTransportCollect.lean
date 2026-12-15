module

public import SFM.PriceTransportExpectation

/-!
# Installing a finite family of calibration records

The index set may include inactive labels. Inactive records have a
fixed dummy value. The kernel installs all requested tickets and
adds their error budgets. Different factors may have different
record alphabets, costs and error guarantees.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample
open scoped Classical
noncomputable section

def miss {Y : Type} (P : Y → Prop) (y : Y) : ℝ := if P y then 0 else 1

theorem miss_nonneg {Y : Type} (P : Y → Prop) (y : Y) : 0 ≤ miss P y := by
  unfold miss
  split <;> simp

namespace Ticket
variable {α J : Type} {Y : J → Type} {S : Finset J} {d : ∀ j, Y j}
    {E : ∀ j, History α → Y j → Prop} {P : ∀ j, Table α → Y j → Prop}

def collected (S : Finset J) (d : ∀ j, Y j) (E : ∀ j, History α → Y j → Prop)
    (l : History α) (a : ∀ j, Y j) : Prop :=
  (∀ j ∈ S, E j l (a j)) ∧ (∀ j ∉ S, a j = d j)

def correct (S : Finset J) (P : ∀ j, Table α → Y j → Prop)
    (f : Table α) (a : ∀ j, Y j) : Prop := ∀ j ∈ S, P j f (a j)

private theorem next_paid {j : J} {l : History α} 
    {a : ∀ j, Y j} {y : Y j} (hy : E j l y) (ha : collected S d E l a) :
    collected (insert j S) d E l (Function.update a j y) := by
  constructor
  · intro i hi
    by_cases he : i = j
    · subst i
      simpa only [Function.update_self] using hy
    · rw [Function.update_of_ne he]
      exact ha.1 i ((mem_insert.mp hi).resolve_left he)
  · intro i hi
    have he : i ≠ j ∧ i ∉ S := by simpa only [mem_insert,not_or] using hi
    rw [Function.update_of_ne he.1]
    exact ha.2 i he.2

private theorem next_bound {j : J} (hj : j ∉ S) (f : Table α)
    (a : ∀ j, Y j) (y : Y j) :
    miss (correct (insert j S) P f) (Function.update a j y) ≤
      miss (P j f) y + miss (correct S P f) a := by
  by_cases h : P j f y ∧ correct S P f a
  · have he : correct (insert j S) P f (Function.update a j y) := by
      intro i hi
      rcases mem_insert.mp hi with he|hi
      · subst i
        simpa only [Function.update_self] using h.1
      · have hn : i ≠ j := fun e => hj (e ▸ hi)
        rw [Function.update_of_ne hn]
        exact h.2 i hi
    simp [miss,he,h.1,h.2]
  unfold miss
  split_ifs <;> norm_num
  exact h ⟨by assumption, by assumption⟩

variable [Fintype α] [DecidableEq α] {h : History α}
    {q b : J → ℕ} {ε : J → ℝ}

theorem collect (S : Finset J) (d : ∀ j, Y j)
    (hv : ∀ j ∈ S, ∃ v, Timed h (q j) (b j) (Ticket (E j)) v ∧
      ∀ f, IsSubmodular f → v f (miss (P j f)) ≤ ε j) :
    ∃ v, Timed h (∑ j ∈ S, q j) (∑ j ∈ S, b j) (Ticket (collected S d E)) v ∧
      ∀ f, IsSubmodular f → v f (miss (correct S P f)) ≤ ∑ j ∈ S, ε j := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ g => g d, fixed ?_, ?_⟩
    · intro l _
      simp [collected]
    · intro f _
      simp [miss,correct]
  | @insert j S hj ih =>
    obtain ⟨v,hv',hgood⟩ := hv j (mem_insert_self _ _)
    obtain ⟨u,hu,hu'⟩ := ih (fun i hi => hv i (mem_insert_of_mem hi))
    rw [sum_insert hj,sum_insert hj]
    refine ⟨fun f g => v f fun y => u f fun a => g (Function.update a j y), ?_, ?_⟩
    · refine post hv' (k := fun y f g => u f fun a => g (Function.update a j y)) ?_
      intro l hl y hy
      exact map (hu.extend hl) (fun a => Function.update a j y)
        (fun t ht _ ha => next_paid (hy t ht) ha)
    · intro f hf
      rw [sum_insert hj]
      have eh := expectation hv' hf
      have et := expectation hu hf
      calc
        _ ≤ v f (fun y => miss (P j f) y + ∑ i ∈ S, ε i) := by
          refine eh.mono fun y _ => (et.mono (k := fun a =>
            miss (P j f) y + miss (correct S P f) a) (fun a _ => next_bound hj f a y)).trans ?_
          rw [et.add,et.const]
          exact add_le_add le_rfl (hu' f hf)
        _ ≤ _ := by rw [eh.add,eh.const]; exact add_le_add (hgood f hf) le_rfl

end Ticket
end
end SFM.PriceTransport
