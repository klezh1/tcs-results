module

public import SFM.FilterMesh

/-!
# A strip of the common primary grid

The number of half-ticks in a primary cell depends only on the fold.
A positive cell always has a threshold where the rectangle covers
the integrated mass when multiplied by twice the cell width.
-/

@[expose] public section
namespace SFM.FilterMesh
open Finset Folds Widths Repair BaseField BaseField.Windows
open scoped Classical
noncomputable section

variable {d N : ℕ}

abbrev width (v : Direction N d) := height (Dyadic.unit d) v
def count (v : Direction N d) : ℕ := 4 * 2 ^ (v.1.val - v.2.2.val)

theorem width_pos (v : Direction N d) : 0 < width v := height_pos (Dyadic.unit_pos d) v

theorem count_le (v : Direction N d) : count v ≤ ticks d := by
  have he : v.1.val - v.2.2.val ≤ d :=
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ v.1.isLt)
  exact Nat.mul_le_mul (by decide : 4 ≤ 16) (Nat.pow_le_pow_right (by decide) he)

theorem exponent (v : Direction N d) : 2 * count v ≤ 2 ^ (d+3) := by
  have he : v.1.val - v.2.2.val ≤ d :=
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ v.1.isLt)
  rw [count,← mul_assoc,pow_add,mul_comm (2^d)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)

theorem tick_hi (v : Direction N d) (j : ℤ) :
    tick (lo (width v) j) (step d) (count v) = hi (width v) j := by
  rw [tick,lo,hi,count,step,width,height,BaseField.span]
  push_cast
  ring

theorem difference (v : Direction N d) (j : ℤ) :
    hi (width v) j - lo (width v) j = width v := by rw [hi,lo]; ring

structure Cell (v : Direction N d) (j : ℤ) : Prop where
  left : lo (width v) j ∈ points d
  right : hi (width v) j ∈ points d

namespace Cell
variable {v : Direction N d} {j : ℤ} (C : Cell v j)
include C

theorem slice : Mesh (points d) (lo (width v) j) (step d) (count v) := by
  obtain ⟨i,_,hi'⟩ := mem_image.mp C.left
  have hb : i + count v ≤ ticks d := by
    apply (tick_increasing (-4) (step_pos d)).le_iff_le.mp
    rw [show tick (-4) (step d) (i + count v) = tick (tick (-4) (step d) i)
      (step d) (count v) by simp only [tick,Nat.cast_add];ring,hi',tick_hi,last]
    exact (limits C.right).2
  rw [← hi']
  exact (mesh d).slice hb

theorem covered {y : ℝ} (hy : y ∈ points d) (hl : lo (width v) j < y) :
    2 * width v ≤ (2:ℝ)^(d+3) * levelGap (points d) y :=
  covers v hy ((limits C.left).1.trans_lt hl)

theorem accepts (H : ℝ → ℝ)
    (hp : 0 < sweep (points d) (lo (width v) j) (hi (width v) j) H) :
    ∃ y ∈ points d, lo (width v) j < y ∧ y ≤ hi (width v) j ∧
      sweep (points d) (lo (width v) j) (hi (width v) j) H ≤ 2 * width v * H y := by
  let Y := (points d).filter (fun y => lo (width v) j < y ∧ y ≤ hi (width v) j)
  have hlt : lo (width v) j < hi (width v) j :=
    sub_pos.mp ((difference v j).symm ▸ width_pos v)
  have hn : Y.Nonempty := ⟨_,mem_filter.mpr ⟨C.right,hlt,le_rfl⟩⟩
  obtain ⟨y,hy,hm⟩ := exists_max_image Y H hn
  obtain ⟨hy',hl,hu⟩ := mem_filter.mp hy
  refine ⟨y,hy',hl,hu,?_⟩
  have hb : sweep (points d) (lo (width v) j) (hi (width v) j) H ≤ width v * H y := by
    conv_rhs => rw [← difference v j,← sweep_const C.left C.right hlt.le]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hm x hx) (levelGap_nonneg _ _)
  rw [mul_assoc]
  linarith only [hb,hp]

end Cell

end
end SFM.FilterMesh
