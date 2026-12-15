module

public import SFM.EpochCountsSlotCount

/-!
# Charging a complete strip survey to the size of its current piece

The bound counts all fields, groups, windows, and four-corner requests.
It leaves seven eighths of the scale allowance for other measurements.
-/

@[expose] public section
namespace SFM.LiveProgress.Strips
open Finset CenterUpdate Sparse Sparse.Parity InformationCost
open scoped Classical
noncomputable section

variable {χ γ ι Q : Type} [Fintype χ] [DecidableEq χ]
  [Fintype ι] [DecidableEq ι] [DecidableEq Q] {n : ℕ}
  {G : Geometry χ γ} {lift : ι ↪ χ} {q : ι → ℝ} {a ζ : ℝ}
  {ε : γ → ℝ} {d : γ → ℕ} {v : γ → Sparse.Data χ n}
  (P : Plans G lift q a ε ζ d v) (proj : Finset ι → Q)
  {s : Budget.Scale} (h : Large s n) (hm : Fintype.card χ ≤ n+2)
  (hd : ∀ k, d k ≤ Nat.clog 2 (n^2))

theorem strip_factor {D j : ℕ} (hD : D ≤ 2 * Nat.clog 2 (n^2)) :
    factor (precision n) (quarter D j) ≤ overhead n ^ 6 := by
  have h₀ := overhead_min n
  have h₁ := clog_overhead (n := n) (show 2 ≤ 64 by decide)
  have hc : Nat.clog 2 (4 * quarter D j) + 1 ≤ overhead n ^ 2 := by
    rw [quarter,show 4 = (2:ℕ)^2 by decide,← pow_add,Nat.clog_pow _ _ (by decide),sq]
    exact le_trans (by omega : _ ≤ 4 * overhead n) (Nat.mul_le_mul_right _ (by omega))
  have hp : 4 * precision n ≤ overhead n ^ 2 := by
    rw [precision,levels,sq (overhead n)]
    exact le_trans (by omega : _ ≤ 8 * overhead n) (Nat.mul_le_mul_right _ (by omega))
  unfold factor
  apply (Nat.add_le_add_right (Nat.mul_le_mul hp hc) 1).trans
  rw [← pow_add]
  exact Nat.pow_lt_pow_right ((show 1 < 2^20 by decide).trans_le h₀) (by decide)

omit [DecidableEq χ] in
theorem group_count (k : Entries χ γ n) :
    Fintype.card (kinds G a ζ d k) ≤ overhead n ^ 2 := by
  change Fintype.card (Families (count a (BaseField.span ζ (d k.1)) (G.factor k.1) k.2.1)) ≤ _
  rw [families_card,sq (overhead n)]
  apply Nat.mul_le_mul _ ((show 2 ≤ 2^20 by decide).trans (overhead_min n))
  have h₁ := (Nat.le_of_lt_succ k.2.1.isLt).trans
    (Nat.le_succ _ |>.trans (clog_overhead (by decide : 2 ≤ 64)))
  unfold count
  split
  · exact h₁
  · exact Nat.zero_le _

include h hm hd

theorem stock_bound (w : γ) :
    (slotStock P proj w).card ≤ overhead n ^ 13 * (G.outside w)ᶜ.card := by
  have hh (l : FieldIndex n (Fintype.card χ)) :
      (blockStock P proj (w,l)).card ≤ overhead n ^ 9 * (G.outside w)ᶜ.card := by
    have hi : d w + l.1.val ≤ 2 * Nat.clog 2 (n^2) := by
      have hx := hd w
      have hl : l.1.val < Nat.clog 2 (n^2) + 1 := l.1.isLt
      omega
    apply le_trans (blockStock_card P proj (w,l) (B := overhead n ^ 6)
      (fun _ => strip_factor hi))
    apply (Nat.mul_le_mul (group_count _)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((show 16 ≤ 2^20 by decide).trans (overhead_min n))))).trans
    dsimp only
    exact le_of_eq (by ring)
  apply le_trans card_biUnion_le
  apply (sum_le_sum fun l _ => hh l).trans
  rw [sum_const,card_univ,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (h.field_count hm)).trans
  rw [← mul_assoc,← pow_add]

theorem slot_cost (w : γ) : ((slotStock P proj w).card : ℝ) ≤
    (1/8 * s.p 1) * ((G.outside w)ᶜ.card : ℝ) := by
  have hs := Nat.cast_le (α := ℝ) |>.mpr (stock_bound P proj h hm hd w)
  rw [Nat.cast_mul,Nat.cast_pow] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have ht : (8:ℝ) ≤ overhead n := by
    exact_mod_cast (show 8 ≤ 2^20 by decide).trans (overhead_min n)
  have hb := mul_le_mul_of_nonneg_right ht (show 0 ≤ (overhead n:ℝ)^13 by positivity)
  rw [← pow_succ'] at hb
  linarith only [hb.trans (h.cost _ (by decide))]

end
end SFM.LiveProgress.Strips
