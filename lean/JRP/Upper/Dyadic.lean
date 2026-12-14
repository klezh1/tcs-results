module

public import JRP.Upper.Defs

/-!
Dyadic cells on a zero-based calendar. A depth-`d` cell is a half-open
interval of width `2^(h-d)`. Its two children meet at the cut, which is
the first date of the right child. Dates determine unique nested cells.
-/

@[expose] public section
namespace JRP.Upper
open Finset

theorem width_pos (h d : ℕ) : 0 < width h d := by
  unfold width
  positivity

theorem width_mul {h d : ℕ} (hd : d ≤ h) : 2^d * width h d = 2^h := by
  rw [width, ← pow_add, Nat.add_sub_of_le hd]

theorem width_step {h d : ℕ} (hd : d < h) : width h d = 2 * width h (d+1) := by
  unfold width
  rw [show h-d = h-(d+1)+1 by omega, pow_succ']

theorem cell_mem {h d c t : ℕ} : t ∈ cell h d c ↔ left h d c ≤ t ∧ t ≤ right h d c := by
  rw [cell, mem_Ico, right]
  have : 0 < (c+1) * width h d := Nat.mul_pos (Nat.succ_pos c) (width_pos h d)
  omega

theorem cell_idx (h d t : ℕ) : t ∈ cell h d (idx h d t) := by
  rw [cell, mem_Ico, left, idx]
  exact ⟨Nat.div_mul_le_self _ _,
    (Nat.div_lt_iff_lt_mul (width_pos h d)).mp (Nat.lt_succ_self _)⟩

theorem idx_eq {h d c t : ℕ} (ht : t ∈ cell h d c) : idx h d t = c :=
  Nat.div_eq_of_lt_le (mem_Ico.mp ht).1 (mem_Ico.mp ht).2

theorem idx_lt {h d t : ℕ} (hd : d ≤ h) (ht : t < 2^h) : idx h d t < 2^d := by
  rw [idx, Nat.div_lt_iff_lt_mul (width_pos h d), width_mul hd]
  exact ht

theorem cell_sub {h d c : ℕ} (hd : d ≤ h) (hc : c < 2^d) : cell h d c ⊆ range (2^h) := by
  intro t ht
  exact mem_range.mpr ((mem_Ico.mp ht).2.trans_le
    ((Nat.mul_le_mul_right (width h d) hc).trans_eq (width_mul hd)))

theorem left_mem (h d c : ℕ) : left h d c ∈ cell h d c :=
  mem_Ico.mpr ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self c) (width_pos h d)⟩

theorem right_mem (h d c : ℕ) : right h d c ∈ cell h d c :=
  cell_mem.mpr ⟨(cell_mem.mp (left_mem h d c)).2, le_rfl⟩

theorem cell_root (h : ℕ) : cell h 0 0 = range (2^h) := by
  simp [cell, left, width]

theorem cell_leaf (h c : ℕ) : cell h h c = {c} := by
  simp [cell, left, width]

theorem left_leaf (h c : ℕ) : left h h c = c := by
  simp [left, width]

theorem idx_leaf (h t : ℕ) : idx h h t = t := by
  simp [idx, width]

theorem left_child {h d : ℕ} (hd : d < h) (c : ℕ) : left h (d+1) (2*c) = left h d c := by
  unfold left
  rw [width_step hd]
  ring

theorem cut_ge {h d : ℕ} (hd : d < h) (c : ℕ) : left h d c ≤ cut h d c := by
  rw [← left_child hd, cut]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem right_child_end {h d : ℕ} (hd : d < h) (c : ℕ) :
    right h (d+1) (2*c+1) = right h d c := by
  unfold right
  rw [width_step hd]
  congr 1
  ring

theorem left_child_end (h d c : ℕ) : right h (d+1) (2*c) + 1 = cut h d c :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos (2*c)) (width_pos h (d+1)))

theorem cell_union {h d : ℕ} (hd : d < h) (c : ℕ) :
    cell h d c = cell h (d+1) (2*c) ∪ cell h (d+1) (2*c+1) := by
  ext t
  rw [mem_union, cell_mem, cell_mem, cell_mem, left_child hd, right_child_end hd]
  have he := left_child_end h d c
  have hlo := cut_ge hd c
  have hhi := (cell_mem.mp (left_mem h (d+1) (2*c+1))).2
  rw [right_child_end hd] at hhi
  unfold cut at he hlo
  omega

theorem cell_disjoint (h d c : ℕ) :
    Disjoint (cell h (d+1) (2*c)) (cell h (d+1) (2*c+1)) := by
  refine disjoint_left.mpr fun t ht ht' => ?_
  have hl := (cell_mem.mp ht).2
  have hr := (cell_mem.mp ht').1
  have he := left_child_end h d c
  unfold cut at he
  omega

theorem idx_child {h d : ℕ} (hd : d < h) (t : ℕ) :
    idx h (d+1) t = 2*idx h d t ∨ idx h (d+1) t = 2*idx h d t+1 := by
  have ht := cell_idx h d t
  rw [cell_union hd, mem_union] at ht
  exact ht.imp idx_eq idx_eq

theorem cell_nested {h d e : ℕ} (hd : d ≤ e) (he : e ≤ h) (t : ℕ) :
    cell h e (idx h e t) ⊆ cell h d (idx h d t) := by
  induction e, hd using Nat.le_induction with
  | base => exact Subset.rfl
  | succ e _ ih =>
    have hlt : e < h := he
    refine Subset.trans ?_ (ih hlt.le)
    rw [cell_union hlt]
    rcases idx_child hlt t with hl | hr
    · rw [hl]
      exact subset_union_left
    · rw [hr]
      exact subset_union_right

end JRP.Upper
