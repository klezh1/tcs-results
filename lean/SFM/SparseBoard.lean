module
public import SFM.SparseGuardNames
public import SFM.SparseShift

/-!
# One signed board for both ranges of sparse periods

All signs, signatures and masks use the same slot origin. Only the
common field coordinates depend on the stored phase, and these
coordinates are blank in a large window. The coding fields have
plain prefix masks for either size.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Widths Folds
noncomputable section

variable {α Y Z : Type} {m N : ℕ} {a δ u R : ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ}

theorem sum_tracks (hy : Tracks N a δ u q y) (hz : Tracks N a δ u q z) :
    Tracks N a δ u q (Sum.elim y z) := by
  refine ⟨hy.positive,hy.low,hy.high,?_⟩
  rintro i ⟨k|k,s⟩
  · exact hy.scores i (k,s)
  · exact hz.scores i (k,s)

theorem sum_signature {x w : α}
    (hs : signature N δ u q (Sum.elim y z) x = signature N δ u q (Sum.elim y z) w) :
    signature N δ u q y x = signature N δ u q y w ∧
    signature N δ u q z x = signature N δ u q z w := by
  constructor
  · funext ⟨k,s⟩; exact congrFun hs (.inl k,s)
  · funext ⟨k,s⟩; exact congrFun hs (.inr k,s)

theorem sum_energy [Fintype α] [Fintype Y] [Fintype Z]
    (N : ℕ) (b u : ℝ) (q : α → ℝ) (y : Y → α → ℝ)
    (z : Z → α → ℝ) (f : Finset α → ℝ) (g : α → ℝ) :
    CountSort.energy (masks N b u q (Sum.elim y z)) f g =
      CountSort.energy (masks N b u q y) f g +
      CountSort.energy (masks N b u q z) f g := by
  simp only [CountSort.energy,Fintype.sum_prod_type,Fintype.sum_sum_type]
  rfl

structure Board (m N : ℕ) (a δ u : ℝ) (q : α → ℝ) (y : Y → α → ℝ) (z : Z → α → ℝ) :
    Prop where
  fresh : Batch m N a δ u q y
  stored : Batch m N a δ u q z
  guard : Guard N a u
  positions : ∀ i, 0 ≤ q i ∧ q i ≤ 1
  fresh_range : ∀ k i, |y k i| ≤ 8
  stored_range : ∀ k i, |z k i| ≤ 8

namespace Board

variable [Fintype α] {s : Budget.Scale}

abbrev Fields (α Y Z : Type) [Fintype α] := Y ⊕ Z ⊕ Option Y

def old (s : Budget.Scale) (R a δ u : ℝ) (k : Fin m) (z : Z → α → ℝ) :=
  if R ≤ s.n ^ ((-1:ℝ)/3) then adjusted a δ u k z else 0

def fields (s : Budget.Scale) (R : ℝ) (N : ℕ) (a δ u : ℝ) (j k : Fin m)
    (q : α → ℝ) (y : Y → α → ℝ) (z : Z → α → ℝ) : Fields α Y Z → α → ℝ :=
  Sum.elim (adjusted a δ u j y)
    (Sum.elim (old s R a δ u k z) (names s R N a δ u q))

variable (B : Board m N a δ u q y z)
include B

theorem tracks (s : Budget.Scale) (R : ℝ) (j k : Fin m) :
    Tracks N a (midpoint a δ u) u q (fields s R N a δ u j k q y z) := by
  refine sum_tracks (B.fresh.adjusted_tracks (B.guard.margin B.positions B.fresh_range) j)
    (sum_tracks ?_ (names_tracks B.guard B.fresh B.positions))
  unfold old
  split
  · exact B.stored.adjusted_tracks (B.guard.margin B.positions B.stored_range) k
  · refine ⟨B.fresh.positive,B.fresh.mid_range.1,B.fresh.mid_range.2,?_⟩
    rintro i ⟨v,t⟩
    cases t <;> simp only [score, Bool.false_eq_true,ite_false,ite_true,
      Pi.zero_apply,add_zero,sub_zero] <;>
      constructor <;> linarith only [B.guard.left,B.guard.right,B.positions i,B.fresh.positive]

theorem slots (j k : Fin m) {x w : α}
    (e : signature N (midpoint a δ u) u q (fields s R N a δ u j k q y z) x =
      signature N (midpoint a δ u) u q (fields s R N a δ u j k q y z) w) :
    Match u q y x w ∧ (R ≤ s.n ^ ((-1:ℝ)/3) → Match u q z x w) := by
  unfold fields at e
  obtain ⟨hy,hz⟩ := sum_signature e
  refine ⟨Match.translated B.fresh (B.guard.margin B.positions B.fresh_range) j hy,?_⟩
  intro hr
  rw [old,ite_eq_left hr] at hz
  exact Match.translated B.stored (B.guard.margin B.positions B.stored_range) k
    (sum_signature hz).1

end Board
end
end SFM.Sparse
