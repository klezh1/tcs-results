module

public import Sketch.Basic

/-!
The hidden set chooses one element in each of m disjoint groups of
size K. The public and hidden valuations are both matroid ranks.
-/

@[expose] public section
namespace Sketch.Lower
open Finset
open scoped Classical
noncomputable section

abbrev Point (m K : ℕ) := Fin m × Fin K
abbrev Label (m K : ℕ) := Fin m → Fin K

def marked {m K : ℕ} (l : Label m K) : Finset (Point m K) :=
  univ.image fun i => (i, l i)

theorem marked_card {m K : ℕ} (l : Label m K) : (marked l).card = m := by
  unfold marked
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

variable {ι : Type}

def plain (m : ℕ) (X : Finset ι) : ℕ := min m X.card

def pool (m b : ℕ) (H X : Finset ι) : ℕ :=
  min (plain m X) (b + (X \ H).card)

def IsRank (r : Finset ι → ℕ) : Prop :=
  r ∅ = 0 ∧ (∀ X, r X ≤ X.card) ∧ (∀ X Y, X ⊆ Y → r X ≤ r Y) ∧
  ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y

end
end Sketch.Lower
