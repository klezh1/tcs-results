module

public import SFM.InternalPriceReference
import Mathlib.Tactic.FieldSimp

/-!
# Choosing the two endpoints of a lifted exchange

A swap replaces the order A,B by B,A. Each atom is evaluated twice,
at its two actual predecessors. The gain on B and loss on A both
have total equal to the four-corner mass. At positive mass divide each
by that same mass and draw the endpoints independently. This works for
arbitrary offsets and ties in the local sign bases.
-/

@[expose] public section
namespace SFM.InternalPrice

open Finset Slab SlabSlack Interleave SignBase

noncomputable section
variable {α β : Type*} [DecidableEq α] [LinearOrder β] (r : α ↪ β)
  {f : Finset α → ℝ}

/-- The sign base on an atom at its specified prefix, extended by zero
to the ambient labels. -/
def onAtom (f : Finset α → ℝ) (P A : Finset α) (x : α) :=
  if h : x ∈ A then atomBase r f P A ⟨x, h⟩ else 0

theorem onAtom_of_mem (f : Finset α → ℝ) (P A : Finset α) {x : α} (hx : x ∈ A) :
    onAtom r f P A x = atomBase r f P A ⟨x, hx⟩ := dite_eq_left hx

theorem onAtom_of_notMem (f : Finset α → ℝ) (P A : Finset α) {x : α} (hx : x ∉ A) :
    onAtom r f P A x = 0 := dite_eq_right hx

/-- Increase on A when it is moved to the left of B. -/
def increase (f : Finset α → ℝ) (P A B : Finset α) (x : α) :=
  onAtom r f P A x - onAtom r f (P ∪ B) A x

theorem increase_nn (hf : IsSubmodular f) {P A B : Finset α}
    (h : Disjoint (P ∪ B) A) (x : α) : 0 ≤ increase r f P A B x := by
  by_cases hx : x ∈ A
  · rw [increase, onAtom_of_mem _ _ _ _ hx, onAtom_of_mem _ _ _ _ hx]
    have hd : Disjoint (P ∪ B) (univ.map (inclusion A)) := by rwa [map_inclusion_univ]
    exact sub_nonneg.mpr ((move_atom_earlier ((inclusion A).trans r) (inclusion A) hf
      subset_union_left hd).1 ⟨x, hx⟩)
  · simp [increase, onAtom, hx]

variable [Fintype α]

theorem onAtom_sum (hf : IsSubmodular f) (P A : Finset α) :
    ∑ x, onAtom r f P A x = f (P ∪ A) - f P := by
  rw [← sum_subset (subset_univ A) (fun x _ hx => onAtom_of_notMem r f P A hx)]
  exact atomBase_total r hf P A fun x => onAtom_of_mem _ _ _ _ x.property

theorem increase_sum (hf : IsSubmodular f) (P A B : Finset α) :
    ∑ x, increase r f P A B x = mass f P A B := by
  unfold increase
  rw [sum_sub_distrib, onAtom_sum r hf, onAtom_sum r hf, mass, union_right_comm P A B]
  ring

/-- The prefix excludes both exchanged atoms. Neither arm needs a
positive mass for the swap location itself to be legal. -/
structure Site (α : Type*) [DecidableEq α] where
  P : Finset α
  A : Finset α
  B : Finset α
  left : Disjoint (P ∪ B) A
  right : Disjoint (P ∪ A) B

namespace Site

variable (q : Site α)

def amount (f : Finset α → ℝ) := mass f q.P q.A q.B

def gain (f : Finset α → ℝ) := increase r f q.P q.B q.A
def loss (f : Finset α → ℝ) := increase r f q.P q.A q.B

def change (f : Finset α → ℝ) (x : α) := q.gain r f x - q.loss r f x

omit [Fintype α] in
theorem amount_nn (hf : IsSubmodular f) : 0 ≤ q.amount f :=
  mass_nonneg hf q.P (disjoint_union_left.mp q.right).2

omit [Fintype α] in
theorem gain_nn (hf : IsSubmodular f) (x : α) : 0 ≤ q.gain r f x :=
  increase_nn r hf q.right x

omit [Fintype α] in
theorem loss_nn (hf : IsSubmodular f) (x : α) : 0 ≤ q.loss r f x :=
  increase_nn r hf q.left x

theorem gain_sum (hf : IsSubmodular f) : ∑ x, q.gain r f x = q.amount f := by
  rw [gain, increase_sum r hf, amount, mass_comm f q.P q.A q.B]

theorem loss_sum (hf : IsSubmodular f) : ∑ x, q.loss r f x = q.amount f :=
  increase_sum r hf q.P q.A q.B

theorem zero_change (hf : IsSubmodular f) (h : q.amount f = 0) (x : α) :
    q.change r f x = 0 := by
  have hg := (sum_eq_zero_iff_of_nonneg (fun i _ => q.gain_nn r hf i)).mp
    ((q.gain_sum r hf).trans h) x (mem_univ _)
  have hl := (sum_eq_zero_iff_of_nonneg (fun i _ => q.loss_nn r hf i)).mp
    ((q.loss_sum r hf).trans h) x (mem_univ _)
  rw [change, hg, hl, sub_zero]

/-- The two endpoint choices conditional on this selected location. -/
def probability (f : Finset α → ℝ) (z : α × α) :=
  q.gain r f z.1 / q.amount f * (q.loss r f z.2 / q.amount f)

omit [Fintype α] in
theorem probability_nn (hf : IsSubmodular f) (z : α × α) : 0 ≤ q.probability r f z :=
  mul_nonneg (div_nonneg (q.gain_nn r hf _) (q.amount_nn hf))
    (div_nonneg (q.loss_nn r hf _) (q.amount_nn hf))

theorem probability_sum (hf : IsSubmodular f) :
    ∑ z, q.probability r f z = if q.amount f = 0 then 0 else 1 := by
  rw [Fintype.sum_prod_type]
  simp only [probability, ← mul_sum, ← sum_div, ← sum_mul, q.gain_sum r hf, q.loss_sum r hf]
  by_cases h : q.amount f = 0
  · simp [h]
  · simp [h]

def endpoints (f : Finset α → ℝ) (hf : IsSubmodular f) : Weights (α × α) where
  mass := q.probability r f
  nn := q.probability_nn r hf
  bound := by rw [q.probability_sum r hf]; split <;> simp

omit [Fintype α] in
theorem endpoints_valid {z : α × α} (h : 0 < q.probability r f z) :
    z.1 ∈ q.B ∧ z.2 ∈ q.A := by
  constructor
  · by_contra hx
    simp [probability, gain, increase, onAtom, hx] at h
  · by_contra hx
    simp [probability, loss, increase, onAtom, hx] at h

/-- Any scalar supplied by the outer sampler is preserved. No positivity
assumption on that scalar is needed. A null exchange returns zero. -/
theorem expectation (hf : IsSubmodular f) (c : ℝ) (x : α) :
    (∑ z : α × α, q.probability r f z * signedPair z.1 z.2 c x) =
      q.change r f x / q.amount f * c := by
  rw [Fintype.sum_prod_type]
  simp only [probability, signedPair, mul_sub, sum_sub_distrib, mul_ite,
    mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have hg : ∑ i, q.gain r f i / q.amount f = q.amount f / q.amount f := by
    rw [← sum_div, q.gain_sum r hf]
  have hl : ∑ i, q.loss r f i / q.amount f = q.amount f / q.amount f := by
    rw [← sum_div, q.loss_sum r hf]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, ← sum_mul, ← mul_sum, hg, hl]
  by_cases h : q.amount f = 0
  · simp [h]
  · simp only [change, div_self h, mul_one, one_mul, sub_div, sub_mul]

end Site
end
end SFM.InternalPrice
