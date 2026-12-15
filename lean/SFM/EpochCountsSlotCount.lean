module

public import SFM.EpochCountsStock
public import SFM.EpochCountsLadder
public import SFM.InformationCostLargeInteger

/-!
# Polylogarithmic number of strip fields and support slots
-/

@[expose] public section
namespace SFM.InformationCost.Large
open Finset Budget
noncomputable section

variable {s : Scale} {n : ℕ} {V : Type} [Fintype V]
  (h : Large s n) (hm : Fintype.card V ≤ n+2) (G : EpochCounts.Grid s n)

theorem support_depth (n : ℕ) : Nat.log 2 (n^3) + 8 ≤ overhead n ^ 2 := by
  have hu := overhead_min n
  have hl := clog_overhead (n := n) (show 3 ≤ 64 by decide)
  have hj := Nat.log_le_clog 2 (n^3)
  rw [sq]
  exact le_trans (by omega : _ ≤ 2 * overhead n) (Nat.mul_le_mul_right _ (by omega))

include h hm

theorem field_count :
    Fintype.card (Sparse.FieldIndex n (Fintype.card V)) ≤ overhead n ^ 4 := by
  rw [Sparse.fieldIndex_card]
  have hh := Nat.mul_le_mul (h.clog (by decide : 2 ≤ 64))
    (Nat.mul_le_mul ((show 256 ≤ 2^20 by decide).trans (overhead_min n))
      (Nat.pow_le_pow_left (h.levels hm) 2))
  rw [← pow_succ' (overhead n) 2,← pow_succ' (overhead n) 3] at hh
  exact hh

theorem slot_count : Fintype.card (EpochCounts.Slot G V) ≤ overhead n ^ 7 := by
  have hr := G.card.trans (support_depth n)
  have he : Fintype.card (EpochCounts.ScaleIndex n) ≤ overhead n ^ 2 := by
    rw [Fintype.card_fin]
    exact le_trans (by omega) (support_depth n)
  have hp : Fintype.card (EpochCounts.Pass V) ≤ overhead n := by
    rw [Fintype.card_fin]
    exact h.levels hm
  have hv : Fintype.card (Option (EpochCounts.Part V n)) ≤ overhead n ^ 5 := by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_prod]
    apply (Nat.add_le_add_right (Nat.mul_le_mul he (Nat.mul_le_mul hp hp)) 1).trans
    rw [← sq,← pow_add]
    exact Nat.pow_lt_pow_right ((show 1 < 2^20 by decide).trans_le (overhead_min n)) (by decide)
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul hr hv).trans_eq (pow_add _ 2 5).symm

theorem entries :
    Fintype.card (LiveProgress.Strips.Entries V (EpochCounts.Slot G V) n) ≤ overhead n ^ 16 := by
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul (h.slot_count hm G) (h.field_count hm)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (overhead_one n) (by decide)

end
end SFM.InformationCost.Large
