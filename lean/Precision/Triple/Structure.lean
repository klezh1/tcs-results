module

public import Precision.Triple.Incidence

/-!
The permutation of the original vertices makes the square core
of the incidence matrix symmetric. Its remaining rows are singletons.
-/

@[expose] public section
namespace Precision.Triple
open Finset

variable {h i j v : ℕ}

theorem core_symm (hh : 6 ≤ h) (hi : i < h+8) (hj : j < h+8) :
    j ∈ raw h i ↔ i ∈ raw h j := by
  obtain ⟨a,b,c,ei,s⟩ := raw_shape hi
  obtain ⟨d,e,f,ej,t⟩ := raw_shape hj
  rw [ei, ej]
  simp only [mem_insert, mem_singleton]
  unfold Shape at s t
  omega

/-- The incident edge for each private vertex, indexed from zero. -/
def privateEdge (h k : ℕ) : ℕ :=
  if k = 0 then 2 else if k = 1 then 4 else h+3+k

theorem privateEdge_lt (h : ℕ) {k : ℕ} (hk : k < 5) :
    privateEdge h k < h+8 := by
  unfold privateEdge
  split_ifs <;> omega

theorem mem_private (hh : 6 ≤ h) (hi : i < h+8) {k : ℕ} (hk : k < 5) :
    h+8+k ∈ raw h i ↔ i = privateEdge h k := by
  obtain ⟨a,b,c,ei,s⟩ := raw_shape hi
  rw [ei]
  simp only [mem_insert, mem_singleton]
  unfold Shape at s
  unfold privateEdge
  split_ifs <;> omega

end Precision.Triple
