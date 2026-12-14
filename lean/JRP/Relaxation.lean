module

public import JRP.Coverage

/-!
A fractional configuration is a finite family of eligible orders bought
with nonnegative rational weights. The LP requires at least one unit of
service for each request. This presentation allows repeated orders.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

abbrev Price := Finset (Finset ℕ) → ℕ

def GoodPrice (f : Price) : Prop :=
  f ∅ = 0 ∧ (∀ A B, A ⊆ B → f A ≤ f B) ∧
    ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

theorem good_fee {Ω : Type} (S : Finset Ω) (W : Ω → Finset ℕ) :
    GoodPrice (fee S W) :=
  ⟨fee_empty S W, fun _ _ => fee_mono S W, fee_submod S W⟩

structure Config (T q : ℕ) where
  indices : Finset ℕ
  day : ℕ → ℕ
  order : ℕ → Finset (Finset ℕ)
  weight : ℕ → ℚ
  day_ok : ∀ j ∈ indices, day j ∈ Icc 1 T
  weight_ok : ∀ j ∈ indices, 0 ≤ weight j
  eligible : ∀ j ∈ indices, ∀ X ∈ order j, X ∈ atoms T q ∧
    (∃ x ∈ X, x ≤ day j) ∧ ∃ x ∈ X, day j ≤ x
  covered : ∀ X ∈ atoms T q, 1 ≤ ∑ j ∈ indices with X ∈ order j, weight j

def charge {T q : ℕ} (f : Price) (C : Config T q) : ℚ :=
  ∑ j ∈ C.indices, C.weight j * f (C.order j)

def integral (T q : ℕ) (f : Price) (F : Rule) : ℕ :=
  ∑ z ∈ Icc 1 T, f (batch T q F z)

/-- Buy each ticket batch to weight 1/q. -/
def uniformPlan (T q : ℕ) (hq : 0 < q) : Config T q where
  indices := Icc 1 T
  day := id
  order := ticket T q
  weight := fun _ => 1/(q : ℚ)
  day_ok := by intro j hj; exact hj
  weight_ok := by intro j _; positivity
  eligible := fun _ _ _ h => ⟨(mem_ticket.mp h).1, ticket_eligible h⟩
  covered := by
    intro X hX
    rw [sum_const, nsmul_eq_mul, ticket_cover hX]
    have hq' : (0:ℚ) < q := Nat.cast_pos.mpr hq
    exact le_of_eq (by field_simp)

theorem uniform_cost (T q : ℕ) (hq : 0 < q) (f : Price) :
    (q : ℚ) * charge f (uniformPlan T q hq) = ↑(∑ z ∈ Icc 1 T, f (ticket T q z)) := by
  change (q : ℚ) * (∑ z ∈ Icc 1 T, 1/(q : ℚ) * (f (ticket T q z) : ℚ)) = _
  rw [mul_sum, Nat.cast_sum]
  have hq' : (0:ℚ) < q := Nat.cast_pos.mpr hq
  apply sum_congr rfl
  intro z _
  field_simp

theorem unit_lower {T q : ℕ} {f : Price} (hf : GoodPrice f)
    {X : Finset ℕ} (hX : X ∈ atoms T q) (hx : 0 < f {X}) (C : Config T q) :
    1 ≤ charge f C := by
  refine le_trans (C.covered X hX) ?_
  unfold charge
  rw [sum_filter]
  apply sum_le_sum
  intro j hj
  have hw := C.weight_ok j hj
  split
  · rename_i h
    have hcost : 1 ≤ f (C.order j) := hx.trans_le (hf.2.1 _ _ (singleton_subset_iff.mpr h))
    exact le_mul_of_one_le_right hw (by exact_mod_cast hcost)
  · exact mul_nonneg hw (Nat.cast_nonneg _)

def leastMark (X : Finset ℕ) : ℕ :=
  if h : X.Nonempty then X.min' h else 0

theorem least_legal {T q : ℕ} (hq : 0 < q) : IsSel q T leastMark := by
  intro X _ hc
  have hx : X.Nonempty := card_pos.mp (by omega)
  have hs : leastMark X ∈ X := by
    unfold leastMark
    rw [dite_eq_left hx]
    exact min'_mem X hx
  exact ⟨⟨_, hs, le_rfl⟩, _, hs, le_rfl⟩

end
end JRP
