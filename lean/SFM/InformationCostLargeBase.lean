module
public import SFM.InformationCostLargeInteger
public import SFM.BaseFieldSeparation

/-!
# Size of the primary and auxiliary field banks

The common window bounds the cutoff depth and both lists of field
coordinates. Its estimate holds even before discarding either of the
fixed bits or passing to the current quotient.
-/

@[expose] public section
namespace SFM.InformationCost
open Budget FiniteMenu Repair
open scoped Classical
noncomputable section

variable {s : Scale} {n : ℕ}

open BaseField

def window (n d : ℕ) := max (Nat.clog 2 (n^8)+1)
  (Fintype.card (PrimarySlot (n+2) d) + Fintype.card (Sparse.Slot (n+2)) + 4)

namespace Large

variable (h : Large s n) {m d : ℕ}
include h

theorem bins_count (hm : m ≤ n+2) : 2 * BaseField.bins m ≤ overhead n := by
  unfold BaseField.bins
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by decide : 2 * 512 ≤ 2^20)).trans (h.levels_scaled hm)

theorem bins : 2 * (BaseField.bins (n+2) : ℝ) ≤ s.p 1 :=
  le_trans (by exact_mod_cast h.bins_count le_rfl :
    2 * (BaseField.bins (n+2) : ℝ) ≤ (overhead n:ℝ)) h.unit_cost

theorem slots (hm : m ≤ n+2) : Fintype.card (Sparse.Slot m) ≤ (overhead n)^3 := by
  rw [Sparse.slot_card,pow_succ' (overhead n) 2]
  exact Nat.mul_le_mul ((show 128 ≤ 2^20 by decide).trans (overhead_min n))
    (Nat.pow_le_pow_left (h.levels hm) _)

theorem cardinal (hm : m ≤ n+2) (hd : Dyadic.Good s d) :
    Fintype.card (PrimarySlot m d) ≤ (overhead n)^6 := by
  unfold PrimarySlot RampSlot
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin]
  have hs := Nat.mul_le_mul (h.dyadic_depth hd)
    (Nat.mul_le_mul (h.slots hm) (h.bins_count hm))
  rw [← pow_succ (overhead n) 3, ← pow_succ' (overhead n) 4] at hs
  apply (Nat.add_le_add_right hs 1).trans
  exact Nat.pow_lt_pow_right ((show 1 < 2^20 by decide).trans_le (overhead_min n))
    (by decide)

theorem core (hm : m ≤ n+2) (hd : Dyadic.Good s d) :
    Fintype.card (PrimarySlot m d) ≤ (overhead n)^10 :=
  (h.cardinal hm hd).trans (Nat.pow_le_pow_right (overhead_one n) (by decide))

theorem windows (hd : Dyadic.Good s d) : window n d ≤ (overhead n)^10 := by
  have hm : 4 ≤ overhead n := (show 4 ≤ 2^20 by decide).trans (overhead_min n)
  have hl := overhead_one n
  refine max_le ((h.clog (by decide : 8 ≤ 64)).trans (Nat.le_self_pow (by decide) _)) ?_
  have hr := (h.slots (m := n+2) le_rfl).trans
    (Nat.pow_le_pow_right hl (show 3 ≤ 6 by decide))
  have hs := h.cardinal (m := n+2) le_rfl hd
  have ht : 4 ≤ (overhead n)^6 := hm.trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 4 * (overhead n)^6 := by omega
    _ ≤ overhead n * (overhead n)^6 := Nat.mul_le_mul_right _ hm
    _ = (overhead n)^7 := (pow_succ' _ 6).symm
    _ ≤ _ := Nat.pow_le_pow_right hl (by decide)

theorem primary (hd : Dyadic.Good s d) :
    (2^64 : ℝ) * (window n d : ℝ)^16 ≤ s.p 1 := by
  have hw : (window n d : ℝ) ≤ (overhead n : ℝ)^10 := by exact_mod_cast h.windows hd
  have ht : (2:ℝ)^16 ≤ overhead n := by
    exact_mod_cast (show 2^16 ≤ 2^20 by decide).trans (overhead_min n)
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) ht 4)
    (pow_le_pow_left₀ (by positivity) hw 16) (by positivity) (by positivity)
  rw [← pow_mul,← pow_mul,← pow_add] at hh
  exact hh.trans (h.cost _ (by decide))

end Large
end
end SFM.InformationCost
