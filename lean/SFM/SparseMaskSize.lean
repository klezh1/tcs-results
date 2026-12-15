module
public import SFM.SparseProgramTile
public import SFM.InformationCostLargeBase
public import SFM.InformationCostLargePool

/-!
# Sizes of the signed mask and tie lists

These bounds use only the padded ground size and the common dyadic
precision. They are valid before a family, ticket or phase is chosen.
-/

@[expose] public section
namespace SFM.InformationCost.Large
open Budget Repair Sparse LiveProgress.Reset.Design
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [Fintype ι]
  {s : Scale} {n d : ℕ} (h : Large s n)
  (hm : Fintype.card V ≤ n+2) (hi : Fintype.card ι ≤ n) (hd : Dyadic.Good s d)

include h hm in
theorem sparse_fresh : Fintype.card (Fresh V n) ≤ overhead n ^ 5 := by
  rw [Fintype.card_option,fieldIndex_card]
  have hp := Nat.mul_le_mul (h.clog (by decide : 2 ≤ 64))
    (Nat.mul_le_mul ((show 256 ≤ 2^20 by decide).trans (overhead_min n))
      (Nat.pow_le_pow_left (h.levels hm) 2))
  rw [← pow_succ' (overhead n) 2,← pow_succ' (overhead n) 3] at hp
  exact (Nat.add_le_add_right hp 1).trans (Nat.pow_lt_pow_right
    ((show 1 < 2^20 by decide).trans_le (overhead_min n)) (by decide))

include h hm hd in
theorem sparse_ties : Fintype.card (Stored V d) ≤ overhead n ^ 7 := by
  rw [Fintype.card_sum]
  have ha := h.cardinal hm hd
  have hb := (h.slots hm).trans (Nat.pow_le_pow_right (overhead_one n)
    (show 3 ≤ 6 by decide))
  rw [pow_succ' _ 6]
  exact (Nat.add_le_add ha hb).trans ((two_mul _).ge.trans
    (Nat.mul_le_mul_right _ ((show 2 ≤ 2^20 by decide).trans (overhead_min n))))

include h hm hi hd in
theorem sparse_fields :
    Fintype.card (Board.Fields ι (Fresh V n) (Stored V d)) ≤ overhead n ^ 7 := by
  have _ := hi
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  have h₁ := (h.sparse_fresh hm).trans (Nat.pow_le_pow_right (overhead_one n)
    (show 5 ≤ 6 by decide))
  have h₂ := h.cardinal hm hd
  have h₃ := (h.slots hm).trans (Nat.pow_le_pow_right (overhead_one n)
    (show 3 ≤ 6 by decide))
  have h₄ : Fintype.card (Option (Fresh V n)) ≤ overhead n ^ 6 := by
    rw [Fintype.card_option]
    exact (Nat.add_le_add_right (h.sparse_fresh hm) 1).trans (Nat.pow_lt_pow_right
      ((show 1 < 2^20 by decide).trans_le (overhead_min n)) (by decide))
  change _ + (Fintype.card (BaseField.PrimarySlot (Fintype.card V) d) +
    Fintype.card (Slot (Fintype.card V)) + _) ≤ _
  rw [pow_succ' _ 6]
  apply le_trans _ (Nat.mul_le_mul_right _ ((show 4 ≤ 2^20 by decide).trans (overhead_min n)))
  omega

include h hm hi hd in
theorem sparse_pool :
    Fintype.card (Board.Fields ι (Fresh V n) (Stored V d)) ≤ pool n :=
  (h.sparse_fields hm hi hd).trans (pool_covers _ (by decide))

end
end SFM.InformationCost.Large

