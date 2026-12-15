module

public import SFM.LiveProgressChoice

/-!
# Persistence of every fold of a saved sparse coordinate

Equality of the rounded value at a birth label determines the whole
sequence of later offsets. The raw distance map itself may have changed.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset CenterUpdate BaseField Sparse
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {E E' : Finset V} {he : E.Nonempty} {he' : E'.Nonempty}
  {u v : V → ℝ} {l l' : V → V → ℝ} {n m d : ℕ} {a ε ζ r b b' : ℝ}
  {s : Budget.Scale}

omit [Fintype V] in
theorem offset_eq (A : Fold E he l a ε ζ m u) (B : Fold E' he' l' a ε ζ m v)
    {i j : V} (h : measured ε ζ m u i = measured ε ζ m v j) (k : ℕ) :
    phase ε ζ m u k i = phase ε ζ m v k j := by
  have hf (z : ℕ) : field ε ζ m u z i = field ε ζ m v z j := by
    induction z with
    | zero =>
      rw [field,field,folded_start,folded_start]
      exact h
    | succ z ih =>
      by_cases hz : z ≤ m
      · rw [A.next hz, B.next hz, Folds.magnitude, Folds.magnitude,
          phase_abs, phase_abs, BaseField.offset, BaseField.offset]
        exact congrArg (fun w => |w - span ζ (m-z)/2|) ih
      · have hy : ¬ z+1 ≤ m := by omega
        simp only [field,folded,ite_eq_right hy]
  have hx : angle ε ζ m u k i = angle ε ζ m v k j :=
    congrArg (fun w => w - span ζ (m-k)/2) (hf k)
  unfold phase
  split
  · rw [Pi.neg_apply, Pi.neg_apply, hx]
  · exact hx

theorem active_phase {x y : Sparse.Data V n}
    (A : Series s E he l r a ε ζ b d x) (B : Series s E' he' l' r a ε ζ b' d y)
    (t : FieldIndex n (Fintype.card V)) {i j : V}
    (h : entry r a ε ζ d x t i = entry r a ε ζ d y t j)
    (k : ℕ) (hk : k < count a (span ζ d) r t.1) :
    phase ε ζ (d+t.1) (prefield a x t) k i = phase ε ζ (d+t.1) (prefield a y t) k j := by
  have ht := (count_active hk).1
  rw [entry, entry, ite_eq_left ht, ite_eq_left ht] at h
  exact offset_eq (A.fold t) (B.fold t) h k

end
end SFM.LiveProgress.Reset
