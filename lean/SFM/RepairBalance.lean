module

public import SFM.RepairMovement

/-!
# Count range within an exact tie or a single bin

The two signs of a field sum to twice the plain score. Therefore their
total slot index varies by a constant within one bin even if the two
individual slot indices vary greatly. The proof allows any intermediate
state of the event list and includes the plain mask in the count.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset
open scoped Classical
noncomputable section

abbrev Signs (Z : Type*) := Option (Bool × Z)

structure Balanced {α Z : Type*} (s : Scores α (Signs Z)) : Prop where
  positive : 0 < s.K
  plain : ∀ i, 1 ≤ s.plain (s.pos i)
  bounds : ∀ j i, 1 ≤ s.signed j i ∧ s.signed j i ≤ 2
  plain_eq : ∀ i, s.signed .none i = s.plain (s.pos i)
  pair : ∀ k i, s.signed (some (true,k)) i + s.signed (some (false,k)) i =
    2 * s.plain (s.pos i)

variable {α ι Z : Type*} {s : Scores α (Signs Z)} {i j : α}

theorem slot_bounds (t : Scores α ι) (S : Finset Event) (e : Event) (he : 1 ≤ e.2) :
    (t.readSlot S e : ℝ) ≤ e.2 * t.K ∧
      e.2 * t.K ≤ (t.readSlot S e : ℝ) + 2 := by
  let v := e.2 * t.K
  have h₀ : 0 ≤ v := mul_nonneg (zero_le_one.trans he) (Nat.cast_nonneg _)
  have hu : (t.readSlot S e : ℝ) ≤ ⌊v⌋₊ := by
    exact_mod_cast (show t.readSlot S e ≤ ⌊v⌋₊ by
      unfold readSlot v; split <;> omega)
  have hl : (⌊v⌋₊ : ℝ) ≤ t.readSlot S e + 1 := by
    exact_mod_cast (show ⌊v⌋₊ ≤ t.readSlot S e + 1 by
      unfold readSlot v; split <;> omega)
  exact ⟨hu.trans (Nat.floor_le h₀), by change v ≤ _; linarith only [hl, Nat.lt_floor_add_one v]⟩

theorem same_plain (t : Scores α ι) {l : Level} {S : Finset Event}
    (h : t.place l S (t.pos i) = t.place l S (t.pos j)) :
    (t.localKey S i).1 = (t.localKey S j).1 := by
  cases l
  · change t.pos i = t.pos j at h
    simp only [localKey, h]
  · exact h

theorem Balanced.pair_le (h : Balanced s) {l : Level} {S : Finset Event}
    (hp : s.place l S (s.pos i) = s.place l S (s.pos j)) (k : Z) :
    (s.localKey S i).2 (some (true,k)) + (s.localKey S i).2 (some (false,k)) ≤
    (s.localKey S j).2 (some (true,k)) + (s.localKey S j).2 (some (false,k)) + 8 := by
  have hh (a : α) :
      (s.localKey S a).1 ≤ s.plain (s.pos a) * s.K ∧
      s.plain (s.pos a) * s.K ≤ ((s.localKey S a).1 : ℝ) + 2 :=
    s.slot_bounds S _ (h.plain a)
  have hs (a : α) (b : Bool) :
      ((s.localKey S a).2 (some (b,k)) : ℝ) ≤ s.signed (some (b,k)) a * s.K ∧
      s.signed (some (b,k)) a * s.K ≤ ((s.localKey S a).2 (some (b,k)) : ℝ) + 2 :=
    s.slot_bounds S _ (h.bounds (some (b,k)) a).1
  have h₁ := congrArg (fun y : ℝ => y * s.K) (h.pair k i)
  have h₂ := congrArg (fun y : ℝ => y * s.K) (h.pair k j)
  have hc := hh i
  rw [same_plain s hp] at hc
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [h₁, h₂, (hs i true).1, (hs i false).1,
    (hs j true).2, (hs j false).2, hc.2, (hh j).1]

variable [Fintype Z]

def total (k : Key (Signs Z)) : ℕ := ∑ a, k.2 a

theorem Balanced.total_le (h : Balanced s) {l : Level} {S : Finset Event}
    (hp : s.place l S (s.pos i) = s.place l S (s.pos j)) :
    total (s.localKey S i) ≤ total (s.localKey S j) + Fintype.card Z * 8 := by
  have hn : (s.localKey S i).2 none = (s.localKey S j).2 none := by
    have he := same_plain s hp
    simp only [localKey, h.plain_eq] at he ⊢
    exact he
  simp only [total, Fintype.sum_option, Fintype.sum_prod_type_right, Fintype.sum_bool, hn]
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  simpa only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] using
    (sum_le_sum (s := univ) (fun k _ => h.pair_le hp k))

end
end SFM.Repair.Phases.Scores
