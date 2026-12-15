module

public import SFM.Kernels
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Data.Rat.Encodable

/-!
# Intersecting finitely many open or closed half-lines

A pair of endpoints needs a strict gap when either endpoint is excluded.
If the largest lower and the smallest upper endpoint coincide, the
pairwise tests ensure that their common point is admissible.
-/

@[expose] public section
namespace SFM.ValueTree.Affine.Search
open Finset Kernels

def bound (strict : Bool) (x y : ℝ) : Prop :=
  if strict then x < y else x ≤ y

theorem bound.le {s : Bool} {x y : ℝ} (h : bound s x y) : x ≤ y := by
  cases s
  · exact h
  · exact le_of_lt h

theorem of_lt {s : Bool} {x y : ℝ} (h : x < y) : bound s x y := by
  cases s
  · exact h.le
  · exact h

theorem join {s t : Bool} {x y z : ℝ} (h : bound s x y) (g : bound t y z) :
    bound (s || t) x z := by
  cases s <;> cases t
  · exact le_trans h g
  · exact lt_of_le_of_lt h g
  · exact lt_of_lt_of_le h g
  · exact lt_trans h g

theorem split_left {s t : Bool} {x y : ℝ} (h : bound (s || t) x y) : bound s x y := by
  cases s
  · exact h.le
  · exact h

theorem split_right {s t : Bool} {x y : ℝ} (h : bound (s || t) x y) : bound t x y := by
  rw [Bool.or_comm] at h
  exact split_left h

theorem between {I : Type} (L U : Finset I) (z : I → ℝ) (strict : I → Bool) :
    (∀ i ∈ L, ∀ j ∈ U, bound (strict i || strict j) (z i) (z j)) ↔
    ∃ y, (∀ i ∈ L, bound (strict i) (z i) y) ∧ (∀ j ∈ U, bound (strict j) y (z j)) := by
  refine ⟨fun h => ?_,fun ⟨_,p,q⟩ i hi j hj => join (p i hi) (q j hj)⟩
  rcases L.eq_empty_or_nonempty with rfl | hl
  · rcases U.eq_empty_or_nonempty with rfl | hu
    · exact ⟨0,by simp⟩
    obtain ⟨j,_,hj⟩ := exists_min_image U z hu
    exact ⟨z j - 1,by simp,fun k hk => of_lt ((sub_lt_self _ zero_lt_one).trans_le (hj k hk))⟩
  obtain ⟨i,hi,p⟩ := exists_max_image L z hl
  rcases U.eq_empty_or_nonempty with rfl | hu
  · exact ⟨z i + 1,fun k hk => of_lt ((p k hk).trans_lt (lt_add_one _)),by simp⟩
  obtain ⟨j,hj,q⟩ := exists_min_image U z hu
  rcases (h i hi j hj).le.eq_or_lt with he|he
  · exact ⟨z i,fun k hk => he.symm ▸ split_left (h k hk j hj),
      fun k hk => split_right (h i hi k hk)⟩
  obtain ⟨y,hy,hz⟩ := exists_between he
  exact ⟨y,fun k hk => of_lt ((p k hk).trans_lt hy),fun k hk => of_lt (hz.trans_le (q k hk))⟩

end SFM.ValueTree.Affine.Search
