module

public import SFM.SlabLocalBirth

/-!
# Birth intervals and their label counts

All constructions use the original set of labels. Multiplicity at a
birth point counts toward the population threshold in its bin.
-/

@[expose] public section
namespace SFM.SlabLocal.Birth.Line
open Finset CenterUpdate
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] (L : Line α)

def slots := (range (⌊1 / L.w⌋₊ + 1)).filter fun j : ℕ =>
  1 ≤ j ∧ ((j : ℝ) + 2) * L.w ≤ 1 ∧ L.good j ∧ L.good (j+1)

theorem mem_slots {j : ℕ} : j ∈ L.slots ↔
    1 ≤ j ∧ ((j : ℝ) + 2) * L.w ≤ 1 ∧ L.good j ∧ L.good (j+1) := by
  rw [slots,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_floor ((le_div_iff₀ L.width).mpr (by linarith only [h.2.1,L.width])))),h⟩⟩

omit [Fintype α] in
theorem next_base (j : ℕ) :
    ((↑(j + 1) : ℝ))*L.w = (j : ℝ)*L.w + L.w := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem intervals_apart {j k : ℕ} (hj : j < k) : L.cut (j+1) ≤ L.cut k := by
  rcases (show j + 1 ≤ k from hj).eq_or_lt with h|h
  · rw [h]
  have hb := mul_le_mul_of_nonneg_right
    (show (↑(j+1) : ℝ)+1 ≤ (k : ℝ) by exact_mod_cast h) L.width.le
  linarith only [hb,(L.cut_bounds (j+1)).2,(L.cut_bounds k).1,L.width]

def intervals : Slabs ↥L.slots L.x L.w L.g where
  lo z := L.cut z.val
  hi z := L.cut (z.val+1)
  width := L.width
  gap := L.guard
  lower z := by
    have hj := (L.mem_slots.mp z.property).1
    have hb := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (z.val : ℝ) by exact_mod_cast hj) L.width.le
    linarith only [hb,(L.cut_bounds z.val).1,L.width]
  upper z := by
    have hh := (L.mem_slots.mp z.property).2.1
    linarith only [hh,(L.cut_bounds (z.val+1)).2,L.next_base z.val,L.width]
  narrow z := by
    linarith only [(L.cut_bounds z.val).1,(L.cut_bounds (z.val+1)).2,
      L.next_base z.val,L.width]
  wide z := by
    linarith only [(L.cut_bounds z.val).2,(L.cut_bounds (z.val+1)).1,
      L.next_base z.val,L.width]
  apart z t hn := by
    rcases lt_or_gt_of_ne (show z.val ≠ t.val from fun h => hn (Subtype.ext h)) with h|h
    · exact Or.inl (L.intervals_apart h)
    · exact Or.inr (L.intervals_apart h)
  clear z i := by
    obtain ⟨h,h'⟩ := (L.mem_slots.mp z.property).2.2
    exact ⟨L.clear_cut h i,L.clear_cut h' i⟩

theorem count_slots : (Fintype.card ↥L.slots : ℝ) ≤ 2/L.w := by
  rw [le_div_iff₀ L.width]
  have hh := L.intervals.packed univ (a := 0) (b := 1) (by norm_num)
    (fun z _ => by linarith only [L.intervals.lower z,L.width])
    (fun z _ => by linarith only [L.intervals.upper z,L.width])
  rw [card_univ] at hh
  linarith only [hh]

theorem in_fibers (z : L.slots) :
    L.intervals.labels z ⊆ L.fiber z.val ∪ L.fiber (z.val+1) := by
  intro i hi
  obtain ⟨hl,hu⟩ := (L.intervals.mem_labels.mp hi)
  change L.cut z.val ≤ L.x i at hl
  change L.x i ≤ L.cut (z.val+1) at hu
  simp only [fiber,mem_union,mem_filter,mem_univ,true_and]
  rcases lt_or_ge (L.x i) ((↑(z.val+1) : ℝ)*L.w) with hb|hb
  · left
    exact L.at_bin i _ ((L.cut_bounds z.val).1.trans hl)
      (by rw [Nat.cast_add,Nat.cast_one] at hb; exact hb)
  · right
    exact L.at_bin i _ hb (by linarith only [hu,(L.cut_bounds (z.val+1)).2,L.width])

theorem count_labels (z : L.slots) :
    ((L.intervals.labels z).card : ℝ) ≤ L.w / (80*L.g) := by
  have hc : ((L.intervals.labels z).card : ℝ) ≤
      (L.fiber z.val).card + ((L.fiber (z.val+1)).card : ℝ) := by
    exact_mod_cast ((card_le_card (L.in_fibers z)).trans (card_union_le _ _))
  obtain ⟨h,h'⟩ := (L.mem_slots.mp z.property).2.2
  unfold good at h h'
  rw [le_div_iff₀ (mul_pos (by norm_num : 0 < (80:ℝ)) L.guard)]
  linarith only [mul_le_mul_of_nonneg_right hc L.guard.le,h,h']

end
end SFM.SlabLocal.Birth.Line
