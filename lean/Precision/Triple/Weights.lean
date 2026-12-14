module

public import Precision.Triple.Recurrence
public import Precision.Triple.Incidence

/-!
The matching weights also price the vertices, with zero prices on
the private vertices. The crucial equality is the sum on each triple.
-/

@[expose] public section
namespace Precision.Triple
open Finset

variable {h i j : ℕ}

def wt (h i : ℕ) : ℚ :=
  if i < 3 then 1/3
  else if i = 3 then 2/3
  else if i < h+4 then X h (i-4)
  else if i = h+4 then P h
  else if i = h+5 then 1 - P h - X h (h-1)
  else if i = h+6 then 1 - P h - X h (h-2)
  else if i = h+7 then 1 - P h
  else 0

@[simp] theorem wt_zero (h : ℕ) : wt h 0 = 1/3 := rfl
@[simp] theorem wt_one (h : ℕ) : wt h 1 = 1/3 := rfl
@[simp] theorem wt_two (h : ℕ) : wt h 2 = 1/3 := rfl
@[simp] theorem wt_three (h : ℕ) : wt h 3 = 2/3 := rfl

theorem wt_chain (ha : 4 ≤ i) (hb : i < h+4) :
    wt h i = X h (i-4) := by
  unfold wt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hb]

theorem wt_X (hj : j < h) : wt h (j+4) = X h j := by
  rw [wt_chain (by omega) (by omega), Nat.add_sub_cancel]

theorem wt_last (hh : 6 ≤ h) : wt h (h+3) = X h (h-1) := by
  rw [wt_chain (by omega) (by omega), show h+3-4 = h-1 by omega]

theorem wt_penult (hh : 6 ≤ h) : wt h (h+2) = X h (h-2) := by
  rw [wt_chain (by omega) (by omega), show h+2-4 = h-2 by omega]

@[simp] theorem wt_P (h : ℕ) : wt h (h+4) = P h := by
  unfold wt
  split_ifs <;> first | rfl | omega

@[simp] theorem wt_Q₁ (h : ℕ) : wt h (h+5) = 1 - P h - X h (h-1) := by
  unfold wt
  split_ifs <;> first | rfl | omega

@[simp] theorem wt_Q₂ (h : ℕ) : wt h (h+6) = 1 - P h - X h (h-2) := by
  unfold wt
  split_ifs <;> first | rfl | omega

@[simp] theorem wt_Q₃ (h : ℕ) : wt h (h+7) = 1 - P h := by
  unfold wt
  split_ifs <;> first | rfl | omega

theorem wt_tail (hi : h+8 ≤ i) : wt h i = 0 := by
  unfold wt
  split_ifs <;> first | rfl | omega

theorem wt_open (hh : 6 ≤ h) (hi : i < h+8) : 0 < wt h i ∧ wt h i < 1 := by
  have hp := P_open hh
  have hq := Q_pos hh
  have ha := X_open hh (show h-1 < h by omega)
  have hb := X_open hh (show h-2 < h by omega)
  unfold wt
  split_ifs
  · norm_num
  · norm_num
  · have hx := X_open hh (show i-4 < h by omega)
    constructor <;> linarith
  · exact hp
  · exact ⟨hq.1, by linarith⟩
  · exact ⟨hq.2, by linarith⟩
  · constructor <;> linarith
  · omega

theorem wt_nonneg (hh : 6 ≤ h) (i : ℕ) : 0 ≤ wt h i := by
  rcases lt_or_ge i (h+8) with hi | hi
  · exact (wt_open hh hi).1.le
  · rw [wt_tail hi]

theorem raw_price (hh : 6 ≤ h) (hi : i < h+8) :
    ∑ j ∈ raw h i, wt h j = 1 := by
  obtain ⟨a,b,c,eq,s⟩ := raw_shape hi
  obtain ⟨hab,hbc,_⟩ := s.ordered hh
  rw [eq, sum_insert (by simp [hab.ne, (hab.trans hbc).ne]),
    sum_insert (by simp [hbc.ne]), sum_singleton]
  rcases s with ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ |
    ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ | ⟨_,_,_,_,_⟩ | ⟨_,rfl,rfl,rfl⟩ |
    ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ |
    ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩
  · rw [wt_last hh, wt_P, wt_Q₁]
    ring
  · rw [wt_penult hh, wt_P, wt_Q₂]
    ring
  · rw [wt_P, wt_Q₃, wt_tail (by omega)]
    ring
  · rw [wt_Q₁, wt_Q₂, wt_Q₃]
    unfold P
    ring
  · have hs := X_step (h := h) (j := h-3) (by omega)
    rw [show h-3+3 = h by omega, show h-3+2 = h-1 by omega, X_end] at hs
    rw [wt_chain (by omega) (by omega), show h+1-4 = h-3 by omega, wt_last hh,
      wt_tail (by omega), ← add_assoc]
    exact hs
  · rw [wt_chain (by omega) (by omega), wt_chain (by omega) (by omega),
      wt_chain (by omega) (by omega), show b-4 = a-4+2 by omega,
      show c-4 = a-4+3 by omega, ← add_assoc]
    exact X_step (by omega)
  · rw [wt_one, wt_X (show 1 < h by omega), wt_X (show 2 < h by omega)]
    linarith [X_start hh (show 1 ≤ 1 by omega)]
  · rw [wt_zero, wt_X (show 0 < h by omega), wt_X (show 1 < h by omega)]
    linarith [X_start hh (show 0 ≤ 1 by omega)]
  · norm_num
  · rw [wt_zero, wt_three, wt_tail (by omega)]
    norm_num
  · rw [wt_one, wt_three, wt_tail (by omega)]
    norm_num
  · rw [wt_two, wt_three, wt_tail (by omega)]
    norm_num

theorem edge_price (hh : 6 ≤ h) (i : Fin (h+8)) :
    ∑ v ∈ edge h i, wt h v.val = 1 := by
  have he := raw_price hh i.isLt
  rw [← edge_image hh i, sum_image (fun _ _ _ _ e => Fin.val_injective e)] at he
  exact he

end Precision.Triple
