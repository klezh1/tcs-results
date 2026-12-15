module
public import SFM.SparseBlend

/-!
# Perturbing a score inside its current slot

A point can move one eighth of a mesh step in at least one direction
without changing any of the threshold tests, including in the presence
of ties. The companion score below is placed at the center of a slot.
-/

@[expose] public section
namespace SFM.Sparse.Safe
open Finset BaseField BaseField.Slots
open scoped Classical
noncomputable section

variable {N : ℕ} {u : ℝ}

def level (b u : ℝ) (t : Fin N) := b + (t.val:ℝ)*u

def forward (N : ℕ) (b u x : ℝ) := ∀ t : Fin N, x < level b u t → x+u/8 < level b u t

def move (N : ℕ) (b u x : ℝ) := if forward N b u x then u/8 else -(u/8)

theorem size (hu : 0 < u) (N : ℕ) (b x : ℝ) : |move N b u x| = u/8 := by
  unfold move
  split
  · exact abs_of_pos (by positivity)
  · rw [abs_neg,abs_of_pos (by positivity)]

theorem gap (hu : 0 < u) (b : ℝ) {j k : Fin N}
    (h : level b u j < level b u k) : level b u j + u ≤ level b u k := by
  have ht : (j.val:ℝ) < k.val := (mul_lt_mul_iff_left₀ hu).mp (lt_of_add_lt_add_left h)
  have ht' : (j.val:ℝ)+1 ≤ k.val := by
    exact_mod_cast (show j.val+1 ≤ k.val from Nat.cast_lt.mp ht)
  unfold level
  linarith only [mul_le_mul_of_nonneg_right ht' hu.le]

theorem same (hu : 0 < u) (b x : ℝ) (t : Fin N) :
    level b u t ≤ x + move N b u x ↔ level b u t ≤ x := by
  unfold move
  split
  · next h =>
    exact ⟨fun ht => le_of_not_gt fun h' => (h t h').not_ge ht,
      fun ht => by linarith only [ht,hu]⟩
  · next h =>
    unfold forward at h
    push Not at h
    obtain ⟨j,hx,hj⟩ := h
    constructor
    · intro ht
      linarith only [ht,hu]
    · intro ht
      linarith only [gap hu b (ht.trans_lt hx),hj,hu]

/-- The midpoint is defined relative to an anchor exactly K steps
below zero. This puts δ/2 halfway between consecutive thresholds. -/
theorem companion (hu : 0 < u) (K : ℕ) (δ : ℝ) {x : ℝ} (hx : |x| ≤ u/8)
    (t : Fin N) :
    level (midpoint (-(K:ℝ)*u) δ u) u t ≤ δ/2 - x ↔ t.val < K := by
  unfold level midpoint
  constructor
  · intro h
    by_contra! hn
    have h' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (K:ℝ) ≤ t.val) hu.le
    linarith only [h,h',hu,(abs_le.mp hx).1]
  · intro h
    have h' : (t.val:ℝ)+1 ≤ K := by exact_mod_cast (show t.val+1 ≤ K from h)
    linarith only [mul_le_mul_of_nonneg_right h' hu.le,hu,(abs_le.mp hx).2]

end
end SFM.Sparse.Safe
