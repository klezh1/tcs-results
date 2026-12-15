module

public import SFM.EpochCountsSlotPrice

/-!
# Two charges for one repaired sparse shelf

For a large radius the live-support condition bounds the entire shelf.
For a small radius the change is local to marked positions, with a
margin of at most five window widths on the physical mesh.
-/

@[expose] public section
namespace SFM
open Finset Budget RestrictionAudit InformationCost Repair
open CenterUpdate.Host.Epoch (mesh)
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {s : Scale}

theorem InformationCost.Large.jump_width (h : Large s n) {α : Type*}
    {Z : Finset α} {width : ℕ} (hZ : (Z.card : ℝ) ≤ s.p 2240000)
    (hR : (width:ℝ) * Dyadic.unit (CenterUpdate.Host.Epoch.mesh s) ≤ s.p (-11000000)) :
    ((4 * (Z.card * (jumpCap s + 5*width)) : ℕ) : ℝ) ≤ s.p 24277590 := by
  have hw : (width:ℝ) ≤ s.p 21000384 := by
    apply le_of_mul_le_mul_right _ (s.positive (-32000384))
    rw [s.mul,show (21000384:ℤ) + -32000384 = -11000000 by decide]
    exact (mul_le_mul_of_nonneg_left (Dyadic.choose s).choose_spec.lower
      (Nat.cast_nonneg width)).trans hR
  have hj : (jumpCap s:ℝ) ≤ s.p 21000384 :=
    (le_add_of_nonneg_right zero_le_one).trans
      ((jump_price s ((show 8194 ≤ 2^20 by decide).trans (overhead_min n))).trans
        ((mul_le_mul_of_nonneg_right h.unit_cost (s.nn 640384)).trans
          ((s.mul _ _).trans_le (s.mono (by decide)))))
  have ht : (jumpCap s:ℝ) + 5 * width ≤ 6 * s.p 21000384 := by
    linarith only [hj,hw]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hZ ht (by positivity) (s.nn _))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [show 4 * (s.p 2240000 * (6 * s.p 21000384)) =
    24 * (s.p 2240000 * s.p 21000384) by ring,s.mul]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (24:ℝ) ≤ 32) (s.nn _)).trans
    (s.step_le (by decide))

namespace Prior.Control.MemoryAt.View
variable {ι : Type} [Fintype ι] {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W : MemoryAt s G ι g} (P : View X b A W) (h : Large s n)

theorem slot_coarse (w : Position G g) (hc : s.p (-11000000) ≤ G.radius w.1) :
    ((P.slot h w).card : ℝ) ≤ s.p 24277600 := by
  have hsize : ((A.piece X b w).card : ℝ) ≤ s.p 21999984 := by
    apply le_of_mul_le_mul_left _ (mul_pos (s.positive 16) (pow_pos (s.positive (-11000000)) 2))
    conv_rhs =>
      rw [sq,s.mul (-11000000),s.mul,s.mul,
        show (16:ℤ) + (-11000000 + -11000000) + 21999984 = 0 by decide,s.pzero]
    have hsub : A.piece X b w ⊆ (A.stack X b).support w.1 A.t :=
      (A.stack X b).inside _ _ _ _
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (s.nn _) hc 2) (s.nn _)) (Nat.cast_le.mpr (card_le_card hsub))
      (Nat.cast_nonneg _) (mul_nonneg (s.nn _) (sq_nonneg _))).trans (P.ready.live.live w.1)
  refine (P.slot_price h w).trans ?_
  rw [mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (s.nn _) (Nat.cast_nonneg _))
    (by norm_num : (1:ℝ)/8 ≤ 1)).trans (s.combine hsize (by decide))

end Prior.Control.MemoryAt.View
end
end SFM
