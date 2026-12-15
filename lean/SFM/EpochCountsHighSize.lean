module

public import SFM.EpochCountsSlotPrice

/-!
# The price of reinstalling all high slots

An active high support has few labels by the live support check. We
can therefore rebuild all its strip measurements at a reset. Between
resets every high slot keeps exactly its former piece.
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt.View
open Finset Budget RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W Y : MemoryAt s G ι g} (P : View X b A W) (h : Large s n)

include P in
theorem kept_high (Q : View X b Y W) (w : Position G g)
    (hw : s.p (-960000) < G.radius w.1) : A.piece X b w = Y.piece X b w := by
  rcases w with ⟨k,_|⟨m,f,j⟩⟩
  · change s.p (-960000) < G.radius k at hw
    simp only [piece,EpochCounts.Stack.piece,ite_eq_left hw]
    exact (P.quiet.high k hw).symm.trans (Q.quiet.high k hw)
  · change s.p (-960000) < G.radius k at hw
    simp only [piece,EpochCounts.Stack.piece,ite_eq_right (not_le.mpr hw)]

include P in
theorem high_size (w : Position G g) (hw : s.p (-960000) < G.radius w.1) :
    ((A.piece X b w).card : ℝ) ≤ s.p 1919984 := by
  refine le_of_mul_le_mul_left ?_ (pow_pos (s.positive (-960000)) 2)
  conv_rhs => rw [sq,s.mul,s.mul,show (-960000:ℤ) + -960000 + 1919984 = -16 by decide]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.nn _) hw.le 2)
    (Nat.cast_nonneg _)).trans
  apply le_of_mul_le_mul_left _ (s.positive 16)
  rw [← mul_assoc,s.mul 16 (-16),show (16:ℤ) + -16 = 0 by decide,s.pzero]
  have hsub : A.piece X b w ⊆ (A.stack X b).support w.1 A.t :=
    (A.stack X b).inside _ _ _ _
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
    (mul_nonneg (s.nn _) (sq_nonneg _))).trans (P.ready.live.live w.1)

def allHigh :=
  (univ.filter (fun w : Position G g => s.p (-960000) < G.radius w.1)).biUnion (P.slot h)

theorem high_price : ((P.allHigh h).card : ℝ) ≤ 1/16 * (s.p 1 * s.p 24277718) := by
  let y := (1/8 * s.p 1) * s.p 1919984
  have hy : 0 ≤ y := mul_nonneg (mul_nonneg (by norm_num) (s.nn _)) (s.nn _)
  have hp : (Fintype.card (Position G g) : ℝ) ≤ s.p 2 :=
    EpochCounts.slots_le h.two P.birth.card h.poly
  unfold allHigh
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  refine le_trans (b := ∑ _ : Position G g, y) ?_ ?_
  · refine le_trans (b := ∑ _w : Position G g with s.p (-960000) < G.radius _w.1, y)
      (sum_le_sum fun w hw => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => hy))
    exact (P.slot_price h w).trans (mul_le_mul_of_nonneg_left
      (P.high_size w (mem_filter.mp hw).2) (mul_nonneg (by norm_num) (s.nn _)))
  · rw [sum_const,card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hp hy).trans ?_
    rw [show s.p 2 * y = 1/8 * (s.p 1 * (s.p 2 * s.p 1919984)) by unfold y; ring,s.mul 2]
    have hl : 2 * s.p 1919986 ≤ s.p 24277718 :=
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 32) (s.nn _)).trans
        (s.step_le (by decide))
    refine le_trans (b := 1/16 * (s.p 1 * (2 * s.p 1919986))) ?_
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (s.nn _)) (by norm_num))
    rw [show (2:ℤ) + 1919984 = 1919986 by decide]
    exact le_of_eq (by ring)

end
end SFM.Prior.Control.MemoryAt.View
