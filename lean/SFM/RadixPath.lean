module
public import SFM.RadixLayer
public import Mathlib.Data.Nat.Log

/-!
# A square number of radix layers

The merge at level q starts with each group of 2^q initial ranks already
sorted by its target ranks. Revealing the target digits from the top down
merges neighboring groups. The last order of each merge is the first order
of the next one, including when the groups are incomplete.
-/

@[expose] public section
namespace SFM.Radix
open Finset SignBase
noncomputable section

variable {α : Type*} [Fintype α] (s p : α ≃ Fin (Fintype.card α))

/-- Enough bits to distinguish all ranks, including the empty ground set. -/
def bits (α : Type*) [Fintype α] := Nat.log 2 (Fintype.card α) + 1

theorem bits_pos : 0 < bits α := Nat.succ_pos _

theorem fits (i : Fin (Fintype.card α)) : i.val / 2 ^ bits α = 0 :=
  Nat.div_eq_of_lt (i.isLt.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))

def block (q : ℕ) (i j : α) : Prop :=
  (s i).val / 2^q < (s j).val / 2^q ∨
    (s i).val / 2^q = (s j).val / 2^q ∧ (p i).val < (p j).val

theorem first (q : ℕ) (i j : α) :
    state s p q (bits α) i < state s p q (bits α) j ↔ block s p q i j := by
  rw [state_lt, fits, fits, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  unfold block
  omega

theorem last (q : ℕ) (i j : α) :
    state s p q 0 i < state s p q 0 j ↔ block s p (q+1) i j := by
  rw [state_lt]
  unfold block
  simp only [pow_zero, Nat.div_one]
  by_cases h : (p i).val = (p j).val
  · obtain rfl := p.injective (Fin.ext h)
    simp
  · omega

def serial (t : ℕ) : α ↪ Rank :=
  state s p (t / bits α) (bits α - t % bits α)

theorem initial_order (i j : α) :
    serial s p 0 i < serial s p 0 j ↔ s i < s j := by
  simp only [serial, Nat.zero_div, Nat.zero_mod, Nat.sub_zero, first, block,
    pow_zero, Nat.div_one, ← Fin.lt_def, Fin.val_inj]
  have h : s i = s j → p i = p j := fun he => congrArg p (s.injective he)
  grind

theorem final_order (i j : α) :
    serial s p (bits α ^ 2) i < serial s p (bits α ^ 2) j ↔ p i < p j := by
  simp only [serial, sq, Nat.mul_div_cancel _ (bits_pos (α := α)), Nat.mul_mod_left,
    Nat.sub_zero, first, block, fits, lt_self_iff_false, true_and, false_or,
    ← Fin.lt_def]

/-- The final time of one merge and the beginning of the next can use
different rank representations with exactly the same predecessor sets. -/
theorem serial_step (t : ℕ) :
    ∃ q r, serial s p t = state s p q (r+1) ∧
      ∀ i j, serial s p (t+1) i < serial s p (t+1) j ↔ state s p q r i < state s p q r j := by
  let m := bits α
  have hm : 0 < m := bits_pos
  let q := t / m
  let b := t % m
  have hrem : b < m := Nat.mod_lt t hm
  have he : b + m * q = t := Nat.mod_add_div t m
  have hs : t + 1 = (b+1) + m * q := by omega
  refine ⟨q, m - (b+1), ?_, ?_⟩
  · change state s p q (m-b) = _
    rw [show m - b = m - (b + 1) + 1 by omega]
  intro i j
  by_cases h : b+1 = m
  · have h' : t+1 = (q+1)*m := by rw [hs, h]; ring
    change state s p ((t+1)/m) (m - (t+1)%m) i < state s p ((t+1)/m) (m - (t+1)%m) j ↔ _
    rw [h', Nat.mul_div_cancel _ hm, Nat.mul_mod_left, Nat.sub_zero, h, Nat.sub_self,
      last, first]
  · have hl : b+1 < m := by omega
    have hq : (t+1) / m = q := by
      rw [hs, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hl, zero_add]
    have hb : (t+1) % m = b+1 := by
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    change state s p ((t+1)/m) (m - (t+1)%m) i < state s p ((t+1)/m) (m - (t+1)%m) j ↔ _
    rw [hq, hb]

variable [DecidableEq α]

theorem same_greedy {δ δ' : Type*} [LinearOrder δ] [LinearOrder δ'] (f : Finset α → ℝ)
    (x : α ↪ δ) (y : α ↪ δ') (h : ∀ i j, x i < x j ↔ y i < y j) :
    greedyOn x f univ = greedyOn y f univ := by
  funext i
  have hp : univ.filter (fun j => x j < x i) = univ.filter (fun j => y j < y i) :=
    filter_congr fun j _ => h j i
  simp only [greedyOn, hp]

end
end SFM.Radix
