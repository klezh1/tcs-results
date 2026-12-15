module
public import SFM.InformationCostRule
public import SFM.RelativeGainScale

/-!
# Decoding the latent words from prefix weights alone

Before the controller has chosen a next experiment it has access to the
row weights of all prefixes. This decoder works without an underlying
probability space of future paths. At a given geometric scale every
edge of the current graph is represented in an earlier slot.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement Ticks Information InformationCost
open scoped Classical
noncomputable section

namespace Rows

variable {L I : Type*} [Fintype L] [Fintype I]
    (X : L → I → Bool) (W : ℕ → I → ℝ) (E : ℕ → I → Prop) (s : Budget.Scale)
    {n R t : ℕ} {d : ℝ}

def inserted (d : ℝ) (t : ℕ) :=
  additions (rowEligible X (W t) d) (rowGraph X W d t)

theorem graph_next (d : ℝ) (t : ℕ) :
    (rowGraph X W d (t+1)).val = inserted X W d t ++ (rowGraph X W d t).val := by
  rw [rowGraph]
  rfl

theorem inserted_length (d : ℝ) (t : ℕ) :
    (inserted X W d t).length ≤ capacity L := by
  have h := Crossing.insertion_bound (rowGraph X W d (t+1)).property
  rw [graph_next, List.length_append, card_univ] at h
  exact (Nat.le_add_right _ _).trans h

theorem graph_covers (d : ℝ) (t : ℕ) :
    Crossing.Covers univ (rowEligible X (W t) d) (rowGraph X W d (t+1)).val := by
  rw [graph_next]
  exact (addition_spec _ _).2.2

theorem entry_at {j : ℕ} (hj : j < slots L) (a : ℕ) :
    rowEntry X W d (slots L * a + j) = (inserted X W d a).reverse[j]? := by
  rw [rowEntry, Nat.mul_add_div (slots_pos L), Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rfl

theorem insertion {e : L × L} (he : e ∈ (rowGraph X W d (t+1)).val) :
    ∃ a, a ≤ t ∧ e ∈ inserted X W d a := by
  induction t with
  | zero =>
    exact ⟨0, le_rfl, (List.mem_append.mp ((graph_next X W d 0) ▸ he)).resolve_right
      (by simp [rowGraph])⟩
  | succ t ih =>
    rw [graph_next] at he
    rcases List.mem_append.mp he with h | h
    · exact ⟨t+1, le_rfl, h⟩
    obtain ⟨a, ha, he⟩ := ih h
    exact ⟨a, ha.trans (Nat.le_succ _), he⟩

theorem location {e : L × L} (he : e ∈ (rowGraph X W d (t+1)).val) :
    ∃ k, k < stamp L t ∧ rowEntry X W d k = some e := by
  obtain ⟨a, ha, he⟩ := insertion X W he
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem (List.mem_reverse.mpr he)
  have hj' : j < capacity L := by
    rw [List.length_reverse] at hj
    exact hj.trans_le (inserted_length X W d a)
  refine ⟨slots L * a + j, lt_of_lt_of_le ?_ ((stamp_strict L).monotone ha), ?_⟩
  · exact Nat.add_lt_add_left (hj'.trans (Nat.lt_succ_self _)) _
  rw [entry_at X W (show j < slots L by unfold slots; omega), List.getElem?_eq_getElem hj, he]

theorem flag_absent (a : ℕ) : rowEntry X W d (flagSlot L a) = none := by
  rw [flagSlot, entry_at X W (show capacity L < slots L by unfold slots; omega)]
  exact List.getElem?_eq_none (by rw [List.length_reverse]; exact inserted_length _ _ _ _)

variable {x y : I} {l : Levels n}

theorem symbol {k : ℕ} (hk : k < stamp L t) (ht : t ≤ R)
    (he : (rowRecords X W E s n R t).record l x = (rowRecords X W E s n R t).record l y) :
    rowSymbol X W E s (unit l) k x = rowSymbol X W E s (unit l) k y := by
  have h := congrFun he ⟨k, hk.trans_le (stamp_le L ht)⟩
  simpa only [rowRecords, word, ite_eq_left hk] using h

theorem erased (ht : t ≤ R) (hl : s.p (-31360000) ≤ unit l) {a : ℕ} (ha : a ≤ t)
    (he : (rowRecords X W E s n R t).record l x = (rowRecords X W E s n R t).record l y) :
    E a x ↔ E a y := by
  have hk : flagSlot L a < stamp L t := by
    rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, flag_slot]
    exact (stamp_strict L).monotone ha
  have h := symbol X W E s hk ht he
  have hd : flagSlot L a / slots L = a := by
    rw [flagSlot, Nat.mul_add_div (slots_pos L), Nat.div_eq_of_lt
      (show capacity L < slots L by unfold slots; omega), Nat.add_zero]
  simp only [rowSymbol, flag_absent, hd, hl, true_and] at h
  by_cases hx : E a x <;> by_cases hy : E a y <;> simp_all

theorem difference (ht : t ≤ R)
    (he : (rowRecords X W E s n R t).record l x = (rowRecords X W E s n R t).record l y)
    {i j : L} (h : (i,j) ∈ (rowGraph X W (unit l) (t+1)).val) :
    bitValue (X i x) - bitValue (X j x) = bitValue (X i y) - bitValue (X j y) := by
  obtain ⟨k, hk, hg⟩ := location X W h
  have hsym := symbol X W E s hk ht he
  simp only [rowSymbol, hg] at hsym
  cases h₁ : X i x <;> cases h₂ : X j x <;> cases h₃ : X i y <;> cases h₄ : X j y <;>
    simp [h₁, h₂, h₃, h₄] at hsym <;> simp [bitValue]

end Rows
end
end SFM.RelativeGain
