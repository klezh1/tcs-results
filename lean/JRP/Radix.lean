module

public import JRP.Calendar

/-!
The radix calendar orders each path by decreasing level. Fixing the digit
immediately below a shared prefix gives a half-open interval of dates,
and the lower digits can never carry into the next such interval.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

theorem child_path {D a r c : ℕ} {x : Seq}
    (hx : x ∈ paths D a) (hr : r ≤ D) (hc : c < a) :
    child x r c ∈ paths D a := by
  exact update_mem_box (j := r-1) hx (by omega) hc

/-- Digits below position `j` fit strictly within a single place of weight
`(a+1)^j`, even when every digit has its largest permitted value. -/
private theorem digits_lt {D a i j : ℕ} {x : Seq} (hx : x ∈ paths D a)
    (hij : i ≤ j) (hj : j ≤ D+1) :
    (∑ t ∈ Ico i j, (x t + 1) * (a+1)^t) < (a+1)^j := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [Ico_self, sum_empty]
    positivity
  | succ j hij ih =>
    have hprev := ih (by omega)
    have hdigit : (x j + 1) * (a+1)^j ≤ a * (a+1)^j :=
      Nat.mul_le_mul_right _ ((mem_box.mp hx).1 j hj)
    have hpow : (a+1)^(j+1) = a * (a+1)^j + (a+1)^j := by
      rw [pow_succ', add_mul, one_mul]
    rw [Nat.Ico_succ_right_eq_insert_Ico hij, sum_insert (by simp)]
    omega

private theorem pt_split {D a i j : ℕ} {x : Seq} (hij : i ≤ j) (hj : j ≤ D+1) :
    pt D a x i = pt D a x j + ∑ t ∈ Ico i j, (x t + 1) * (a+1)^t := by
  have hdis : Disjoint (Ico i j) (Ico j (D+1)) := by
    refine disjoint_left.mpr fun _ ht ht' => ?_
    exact not_lt_of_ge (mem_Ico.mp ht').1 (mem_Ico.mp ht).2
  rw [add_comm (pt D a x j)]
  unfold pt
  rw [← sum_union hdis, Ico_union_Ico_eq_Ico hij hj]

theorem pt_mem {D a i : ℕ} {x : Seq}
    (hx : x ∈ paths D a) (hi : i ∈ Icc 1 D) :
    pt D a x i ∈ Icc 1 (horizon D a) := by
  have h := (mem_Icc.mp hi).2
  refine mem_Icc.mpr ⟨?_, (digits_lt hx (by omega : i ≤ D+1) le_rfl).le⟩
  change 0 < ∑ t ∈ Ico i (D+1), (x t + 1) * (a+1)^t
  exact sum_pos (fun _ _ => by positivity) ⟨i, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

theorem pt_strict {D a i j : ℕ} {x : Seq}
    (_hx : x ∈ paths D a) (hij : i < j) (hj : j ≤ D) :
    pt D a x j < pt D a x i := by
  rw [pt_split hij.le (hj.trans (Nat.le_succ D))]
  exact Nat.lt_add_of_pos_right (sum_pos (fun _ _ => by positivity)
    ⟨i, mem_Ico.mpr ⟨le_rfl, hij⟩⟩)

theorem pt_child_eq {D a i r c : ℕ} {x : Seq}
    (hr : 1 ≤ r) (hi : r ≤ i) : pt D a (child x r c) i = pt D a x i := by
  unfold pt
  refine sum_congr rfl fun t ht => ?_
  have ht' := (mem_Ico.mp ht).1
  rw [child, Function.update_of_ne (by omega : t ≠ r-1)]

theorem pt_child_sector {D a i r c : ℕ} {x : Seq}
    (hx : x ∈ paths D a) (hr : r ≤ D) (hc : c < a)
    (hi : i < r) : pt D a (child x r c) i ∈ sector D a x r c := by
  have hr' : 0 < r := by omega
  have hstart : pt D a (child x r c) (r-1) = pt D a x r + (c+1) * (a+1)^(r-1) := by
    rw [pt_split (Nat.sub_le r 1) (hr.trans (Nat.le_succ D)), pt_child_eq hr' le_rfl,
      Nat.Ico_pred_singleton hr', sum_singleton, child, Function.update_self]
  have hlo : i ≤ r-1 := by omega
  have hhi : r-1 ≤ D+1 := by omega
  have htail := digits_lt (child_path hx hr hc) hlo hhi
  have hnext : (c+2) * (a+1)^(r-1) = (c+1) * (a+1)^(r-1) + (a+1)^(r-1) :=
    Nat.succ_mul (c+1) _
  rw [sector, mem_Ico, pt_split hlo hhi, hstart]
  omega

theorem sectors_disjoint {D a r c e : ℕ} {x : Seq}
    (hne : c ≠ e) : Disjoint (sector D a x r c) (sector D a x r e) := by
  refine disjoint_left.mpr fun z hz hz' => ?_
  rw [sector, mem_Ico] at hz hz'
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul_right ((a+1)^(r-1)) (by omega : c+2 ≤ e+1)
    omega
  · have := Nat.mul_le_mul_right ((a+1)^(r-1)) (by omega : e+2 ≤ c+1)
    omega

end
end JRP
