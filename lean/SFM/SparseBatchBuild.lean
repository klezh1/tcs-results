module
public import SFM.SparseBatch
public import SFM.SparseSurveyBuild
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An explicit auxiliary mesh for a signed batch

If the period contains L ticks, subdivide each tick A times. The
resulting grid spacing R/A then has L independent phase choices.
Fields already aligned to a finer lattice may use B times as many
phases. The coarse slots and start position can be shared across both
batches, with no dependence on future sparse support choices.
-/

@[expose] public section
namespace SFM.Sparse
open BaseField Repair
noncomputable section

variable {ι Z : Type} {L m A B : ℕ} {ζ R : ℝ} {q : ι → ℝ} {z : Z → ι → ℝ}

theorem refine_tick {x : ℝ} (h : aligned 0 ζ x) (ha : 0 < A) :
    aligned 0 (ζ / A) x := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨k * (A:ℤ),?_⟩
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc, mul_div_cancel₀ _
    (Nat.cast_pos.mpr ha).ne']

def origin (m : ℕ) (R : ℝ) := -12 * m * R

theorem origin_tick (m : ℕ) (hL : R = (L:ℝ)*ζ) : aligned 0 ζ (origin m R) := by
  refine ⟨-12 * (m:ℤ) * L,?_⟩
  rw [origin,hL]
  push_cast
  ring

theorem batch_scores (ha : 0 < A) (hcover : 1 ≤ (m:ℝ) * R)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hz : ∀ k i, |z k i| ≤ 8)
    (i : ι) (v : Z × Bool) :
    origin m R ≤ Slots.score q z v i ∧
      Slots.score q z v i ≤ origin m R + ((24*m*A:ℕ):ℝ)*(R/A) := by
  have hlen : ((24*m*A:ℕ):ℝ)*(R/A) = 24 * (m:ℝ)*R := by
    rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (Nat.cast_pos.mpr ha).ne',
      Nat.cast_mul,Nat.cast_ofNat]
  rw [hlen,origin]
  obtain ⟨x,b⟩ := v
  cases b <;> simp only [Slots.score, Bool.false_eq_true,ite_false,ite_true,
    Pi.add_apply,Pi.sub_apply] <;>
    constructor <;> linarith only [hcover, hq i, abs_le.mp (hz x i)]

variable [Fintype ι] [Fintype Z]

theorem lattice_batch (hA : 0 < A) (hB : 0 < B) (hζ : 0 < ζ)
    (hR : 0 < R) (hl : R = (L:ℝ)*ζ) (hcover : 1 ≤ (m:ℝ) * R)
    (hq : ∀ i, (0 ≤ q i ∧ q i ≤ 1) ∧ aligned 0 ζ (q i))
    (hz : ∀ k i, |z k i| ≤ 8 ∧ aligned 0 (ζ/B) (z k i)) :
    Batch (L*B) (24*m*A) (origin m R) (ζ/B/A) (R/A) q z := by
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by simp [hl,h] at hR
  refine Batch.of_lattice (Nat.mul_pos hL hB)
    (div_pos (div_pos hζ (Nat.cast_pos.mpr hB)) (Nat.cast_pos.mpr hA)) ?_
    (refine_tick (refine_tick (origin_tick m hl) hB) hA)
    (fun i => refine_tick (refine_tick (hq i).2 hB) hA)
    (fun k i => refine_tick (hz k i).2 hA)
    (batch_scores hA hcover (fun i => (hq i).1) (fun k i => (hz k i).1))
  rw [hl,Nat.cast_mul,← mul_div_assoc,mul_assoc,mul_div_cancel₀ _
    (Nat.cast_pos.mpr hB).ne']

end
end SFM.Sparse
