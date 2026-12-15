module
public import SFM.SparseBoardBuild
public import SFM.LiveProgressLattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The finite phase and slot stock for the joint lattice

The refinement factor depends only on the public dyadic grid. It
is independent of the history, the live label set, and the choice
of a sparse group or a strip.
-/

@[expose] public section
namespace SFM.Sparse
open Repair LiveProgress
noncomputable section

def refinement (d : ℕ) := 16 * Dyadic.size d ^ 2

theorem refinement_pos (d : ℕ) : 0 < refinement d :=
  Nat.mul_pos (by decide) (pow_pos (Dyadic.size_pos d) _)

theorem refinement_tick (d : ℕ) :
    Dyadic.unit d / refinement d = LiveProgress.Reset.meshSize d := by
  have h : 0 < (Dyadic.size d : ℝ) := Nat.cast_pos.mpr (Dyadic.size_pos d)
  rw [LiveProgress.Reset.meshSize,refinement,Dyadic.unit]
  push_cast
  field_simp

variable {s : Budget.Scale} {n d L A : ℕ}

theorem refinement_bound (hd : Dyadic.Good s d) (hs : s.n = n) :
    refinement d ≤ n^3 := by
  have h₁ : (Dyadic.size d : ℝ) ≤ s.p 32000384 := by
    apply le_of_mul_le_mul_right _ (s.positive (-32000384))
    rw [s.mul, show (32000384:ℤ) + -32000384 = 0 by decide, s.pzero]
    exact (mul_le_mul_of_nonneg_left hd.lower (Nat.cast_nonneg _)).trans_eq
      (Dyadic.size_unit d)
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  rw [sq (s.p _), s.mul] at h₂
  have h₃ : (16:ℝ) * (Dyadic.size d:ℝ)^2 ≤ s.p 96000000 := by
    linarith only [s.step_le (show (32000384:ℤ) + 32000384 < 96000000 by decide),
      h₂, s.nn (32000384 + 32000384)]
  rw [show s.p 96000000 = s.n^3 by rw [pow_succ,sq,← s.unit,s.mul,s.mul]; rfl,hs] at h₃
  unfold refinement
  exact_mod_cast h₃

theorem phase_stock (hd : Dyadic.Good s d) (hs : s.n = n) (hl : L ≤ 8*n^2) :
    L * refinement d ≤ 8*n^5 :=
  (Nat.mul_le_mul hl (refinement_bound hd hs)).trans_eq (by ring)

theorem slot_stock (S : Subdivision s A) (hs : s.n = n) :
    24*n^2*A ≤ 24*n^3 :=
  (Nat.mul_le_mul_left (24*n^2) (S.bound hs)).trans_eq (by ring)

end
end SFM.Sparse
