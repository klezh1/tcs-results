module

public import JRP.Upper.Configs
public import JRP.Upper.Subadd

/-!
Grouping vectors by their assigned dates cannot increase their total
Lovász price. This handles both combining orders into fractional columns
and compressing the calendar to release dates.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Rate ι}
variable {T : ℕ} {A : Finset ι} {lo hi : ι → ℕ}

private theorem merge_price (hf : OK f) (T : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) (v : Table ι) :
    frac T (fun _ => f) (fun t i => ∑ j ∈ S, if d j = t then v j i else 0) ≤
      ∑ j ∈ S, lov f (v j) := by
  let y (t j : ℕ) : Vec ι := if d j = t then v j else 0
  have hcol (t : ℕ) : (fun i => ∑ j ∈ S, if d j = t then v j i else 0) =
      ∑ j ∈ S, y t j := by
    funext i
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simp only [sum_insert hj, Pi.add_apply, ih]
      by_cases he : d j = t <;> simp [y, he]
  calc
    _ ≤ ∑ t ∈ range T, ∑ j ∈ S, lov f (y t j) := by
      exact sum_le_sum fun t _ =>
        (congrArg (lov f) (hcol t)).trans_le (lov_many hf S (y t))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      have he (t : ℕ) : lov f (y t j) = if d j = t then lov f (v j) else 0 := by
        unfold y
        split
        · rfl
        · exact lov_zero hf
      simp only [he, sum_ite_eq]
      split
      · exact le_rfl
      · exact Nat.zero_le _

private theorem order_price (hf : OK f) (S : Finset ι) (a : ℕ) :
    lov f (fun i => if i ∈ S then a else 0) = a * f S := by
  let v : Vec ι := fun i => if i ∈ S then a else 0
  have hv (i : ι) : v i ≤ a := by
    unfold v
    split <;> simp
  have hl (j : ℕ) (hj : j ∈ range a) : layer v j = S := by
    ext i
    rw [mem_layer]
    by_cases hi : i ∈ S <;> simp [v, hi, mem_range.mp hj]
  rw [lov_range hf hv, sum_congr rfl (fun j hj => congrArg f (hl j hj)),
    sum_const, card_range, Nat.nsmul_eq_mul]

theorem units_price (hf : OK f) (P : Plan T A lo hi) (a : ℕ → ℕ) :
    frac T (fun _ => f) (units P a) ≤ ∑ j ∈ P.indices, a j * f (P.W j) := by
  let v (j : ℕ) : Vec ι := fun i => if i ∈ P.W j then a j else 0
  have hu : units P a = fun t i =>
      ∑ j ∈ P.indices, if P.date j = t then v j i else 0 := by
    funext t i
    refine sum_congr rfl fun j _ => ?_
    by_cases hd : P.date j = t
    · by_cases hi : i ∈ P.W j <;> simp [v, hd, hi]
    · simp [hd]
  rw [hu]
  exact (merge_price hf T P.indices P.date v).trans
    (sum_le_sum fun j _ => (order_price hf (P.W j) (a j)).le)

theorem press_price (hf : OK f) (T U : ℕ) (R : Finset ℕ) (x : Table ι) :
    frac U (fun _ => f) (press T R x) ≤ frac T (fun _ => f) x :=
  merge_price hf U (range T) (ordDay R) x

theorem trim_price (hf : OK f) (T K : ℕ) (x : Table ι) :
    frac T (fun _ => f) (trim K x) ≤ frac T (fun _ => f) x :=
  sum_le_sum fun _ _ => lov_mono hf (fun _ => min_le_left _ _)

end
end JRP.Upper
