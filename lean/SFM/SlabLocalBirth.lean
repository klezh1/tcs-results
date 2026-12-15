module

public import SFM.CenterUpdateExpose

/-!
# Choosing the treated intervals on the birth line

The candidate cuts of a bin lie strictly inside the bin and are spaced
by eight guard widths. A label excludes at most one candidate. This
gives deterministic clear cuts at all bins of small population. Two
consecutive clear cuts enclose a treated interval away from the ends.
-/

@[expose] public section
namespace SFM.SlabLocal.Birth
open Finset CenterUpdate
open scoped Classical
noncomputable section

structure Line (α : Type*) where
  x : α → ℝ
  w : ℝ
  g : ℝ
  width : 0 < w
  guard : 0 < g
  room : 80*g ≤ w
  box : ∀ i, 0 ≤ x i ∧ x i ≤ 1

namespace Line
variable {α : Type*} (L : Line α)

def bin (i : α) : ℕ := ⌊L.x i / L.w⌋₊

theorem bounds (i : α) :
    (L.bin i : ℝ)*L.w ≤ L.x i ∧ L.x i < ((L.bin i : ℝ)+1)*L.w :=
  ⟨(le_div_iff₀ L.width).mp (Nat.floor_le (div_nonneg (L.box i).1 L.width.le)),
    (div_lt_iff₀ L.width).mp (Nat.lt_floor_add_one _)⟩

theorem at_bin (i : α) (j : ℕ) (hl : (j : ℝ)*L.w ≤ L.x i)
    (hu : L.x i < ((j : ℝ)+1)*L.w) : L.bin i = j := by
  have aux {a b : ℕ} (h : a < b) :
      ((a : ℝ)+1)*L.w ≤ (b : ℝ)*L.w :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) L.width.le
  rcases lt_trichotomy (L.bin i) j with h|h|h
  · exact ((L.bounds i).2.not_ge ((aux h).trans hl)).elim
  · exact h
  · exact (hu.not_ge ((aux h).trans (L.bounds i).1)).elim

variable [Fintype α]

def fiber (j : ℕ) := univ.filter fun i => L.bin i = j

def good (j : ℕ) := 160 * L.g * (L.fiber j).card ≤ L.w

def clear (a : ℝ) := ∀ i, 4*L.g ≤ |L.x i - a|

def candidate (j r : ℕ) := (j : ℝ)*L.w + (4 + 8*(r : ℝ))*L.g

theorem candidate_bounds {j r : ℕ} (hj : L.good j) (hr : r ≤ (L.fiber j).card) :
    (j : ℝ)*L.w + 4*L.g ≤ L.candidate j r ∧
    L.candidate j r ≤ (j : ℝ)*L.w + L.w/10 := by
  unfold candidate
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr : (r : ℝ) ≤ _) L.guard.le
  unfold good at hj
  constructor
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) L.guard.le]
  · linarith only [hb,hj,L.room]

omit [Fintype α] in
theorem candidate_gap {j r t : ℕ} (h : r < t) :
    L.candidate j r + 8*L.g ≤ L.candidate j t := by
  have hc : (r : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast h
  unfold candidate
  linarith only [mul_le_mul_of_nonneg_right hc L.guard.le]

theorem clear_exists {j : ℕ} (hj : L.good j) :
    ∃ a, ((j : ℝ)*L.w ≤ a ∧ a ≤ (j : ℝ)*L.w + L.w/10) ∧ L.clear a := by
  by_contra! hn
  let N := (L.fiber j).card
  have bad (r : Fin (N+1)) :
      ∃ i : L.fiber j, |L.x i.val - L.candidate j r.val| < 4*L.g := by
    obtain ⟨hl,hu⟩ := L.candidate_bounds hj (Nat.le_of_lt_succ r.isLt)
    have hc : ¬ L.clear (L.candidate j r.val) :=
      hn _ ⟨by linarith only [hl,L.guard],hu⟩
    unfold clear at hc
    push Not at hc
    obtain ⟨i,hi⟩ := hc
    have hb := L.at_bin i j (by linarith only [hl,(abs_lt.mp hi).1])
      (by linarith only [hu,(abs_lt.mp hi).2,L.room,L.width])
    exact ⟨⟨i,by simp [fiber,hb]⟩,hi⟩
  choose f hf using bad
  have strict (r t : Fin (N+1)) (h : r.val < t.val) : f r ≠ f t := by
    intro he
    have hu := (abs_lt.mp (hf r)).2
    rw [he] at hu
    linarith only [hu,(abs_lt.mp (hf t)).1,L.candidate_gap (j := j) h]
  have hinj : Function.Injective f := by
    intro r t he
    rcases lt_trichotomy r.val t.val with h|h|h
    · exact (strict _ _ h he).elim
    · exact Fin.ext h
    · exact (strict _ _ h he.symm).elim
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe] at h
  exact (Nat.not_succ_le_self N) h

def cut (j : ℕ) := if h : L.good j then (L.clear_exists h).choose else (j : ℝ)*L.w

theorem cut_bounds (j : ℕ) :
    (j : ℝ)*L.w ≤ L.cut j ∧ L.cut j ≤ (j : ℝ)*L.w + L.w/10 := by
  rw [cut]
  split
  · rename_i h
    exact (L.clear_exists h).choose_spec.1
  · exact ⟨le_rfl,by linarith only [L.width]⟩

theorem clear_cut {j : ℕ} (hj : L.good j) : L.clear (L.cut j) := by
  rw [cut,dite_eq_left hj]
  exact (L.clear_exists hj).choose_spec.2

end Line
end
end SFM.SlabLocal.Birth
