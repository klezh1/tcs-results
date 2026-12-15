module

public import SFM.SlabTilt
public import SFM.Budget

/-!
# From separating coordinates to the tilted geometry

The radius is set by the distortion and the number of coordinates.
The order tolerance also accounts for the number of layers of the
radix sort. The constructor uses just one witness coordinate for each
pair and a bound on the product of these explicit factors.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack
noncomputable section

variable {ι F : Type*} [Fintype ι] [Fintype F] [Nonempty F]

structure Embedding (metric : ι → ι → ℝ) (F : Type*) [Fintype F] [Nonempty F] (η : ℝ) where
  fields : F → ι → ℝ
  distortion : ℝ
  distortion_ge : 1 ≤ distortion
  separates : ∀ i j, metric i j ≤
    distortion * univ.sup' univ_nonempty (fun k => |fields k i - fields k j|)
  radius : ℝ
  positive : 0 < radius
  radius_le : radius ≤ (128 * distortion * (Fintype.card F : ℝ) ^ 3)⁻¹
  slope : 0 ≤ η
  radix : Radix.allowance ι F * η ≤ radius

namespace Embedding
variable {d : ι → ι → ℝ} {C η : ℝ}

def factor (ι F : Type*) [Fintype ι] [Fintype F] (C : ℝ) :=
  Radix.allowance ι F * (128 * C * (Fintype.card F : ℝ) ^ 3)

def of_witness (w : F → ι → ℝ) (hc : 1 ≤ C)
    (hw : ∀ i j, ∃ k, d i j ≤ C * |w k i - w k j|)
    (he : 0 ≤ η) (hf : factor ι F C * η ≤ 1) : Embedding d F η where
  fields := w
  distortion := C
  distortion_ge := hc
  separates i j := by
    obtain ⟨k, hk⟩ := hw i j
    exact hk.trans (mul_le_mul_of_nonneg_left
      (le_sup' (fun t => |w t i - w t j|) (mem_univ k)) (zero_le_one.trans hc))
  radius := (128 * C * (Fintype.card F : ℝ) ^ 3)⁻¹
  positive := by
    have := zero_lt_one.trans_le hc
    have := Fintype.card_pos (α := F)
    positivity
  radius_le := le_rfl
  slope := he
  radix := by
    have := zero_lt_one.trans_le hc
    have := Fintype.card_pos (α := F)
    rw [← one_div, le_div_iff₀ (by positivity)]
    rw [mul_right_comm]
    exact hf

def of_scale (s : Budget.Scale) (w : F → ι → ℝ) (hc : 1 ≤ C)
    (hw : ∀ i j, ∃ k, d i j ≤ C * |w k i - w k j|)
    (hf : factor ι F C ≤ s.p 1) : Embedding d F (s.p (-1)) :=
  of_witness w hc hw (s.nn _) (by
    apply le_trans (mul_le_mul_of_nonneg_right hf (s.nn (-1)))
    rw [s.mul]
    exact s.pzero.le)

theorem factor_bound {P : ℝ} (hp : 1 ≤ P)
    (hd : ((Radix.bits ι ^ 2 : ℕ) : ℝ) + 1 ≤ P)
    (hc : 1 ≤ C) (hc' : C ≤ P) (hn : (Fintype.card F : ℝ) ≤ P) :
    factor ι F C ≤ 1536 * P ^ 6 := by
  have hp' := zero_lt_one.trans_le hp
  have hc₀ := zero_lt_one.trans_le hc
  have hu : 4 * (Fintype.card F : ℝ) + 2 ≤ 6 * P := by linarith only [hp, hn]
  have hr : Radix.allowance ι F ≤ 2 * P * (6 * P) := by
    unfold Radix.allowance
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd zero_le_two) hu
      (by positivity) (by positivity)
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left hc' (by norm_num : (0 : ℝ) ≤ 128))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3) (by positivity) (by positivity)
  exact (mul_le_mul hr ht (by positivity) (by positivity)).trans_eq (by ring)

end Embedding
end
end SFM.LiveProgress
