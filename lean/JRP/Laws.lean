module

public import JRP.Box

/-!
Support of the finite distribution in the ordered selector lemma.
The first box supplies the decrements, and the second chooses one gap at
every exponent. The top exponent is reserved for the terminal date.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

theorem expo_lt {m : ℕ} {u : Seq} (i : ℕ) : expo m u i < 2^m := by
  have : 0 < 2^m := by positivity
  unfold expo
  omega

/-- The unspent part of the geometric budget after the first `i` decrements. -/
private theorem decrement_bound {m : ℕ} {u : Seq} (hu : u ∈ us m)
    {i : ℕ} (hi : i ≤ m) :
    (∑ k ∈ range i, (u k + 1)) + 2^(m-i) ≤ 2^m := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hprev := ih (by omega)
    have hui : u i < widths m i := (mem_box.mp hu).1 i hi
    unfold widths at hui
    have hpow : 2^(m-i) = 2^(m-(i+1)) * 2 := by
      rw [show m-i = m-(i+1)+1 by omega, pow_succ]
    rw [sum_range_succ]
    omega

theorem expo_pos {m : ℕ} {u : Seq} (hu : u ∈ us m) {i : ℕ} (hi : i < m) :
    0 < expo m u i := by
  have hbudget := decrement_bound hu hi.le
  have hremaining : 2^1 ≤ 2^(m-i) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold expo
  omega

theorem expo_strict {m : ℕ} {u : Seq} (hu : u ∈ us m) {i j : ℕ}
    (hij : i < j) (hj : j < m) : expo m u j < expo m u i := by
  have hmono : StrictMono (fun n => ∑ k ∈ range n, (u k + 1)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [sum_range_succ]
    omega
  have hsum : (∑ k ∈ range i, (u k + 1)) < ∑ k ∈ range j, (u k + 1) := hmono hij
  have hpos := expo_pos hu hj
  unfold expo at hpos ⊢
  omega

/-- Different exponents give disjoint, ordered ranges of gaps for every draw. -/
theorem gap_strict {m B : ℕ} {v : Seq} (hB : 2 ≤ B) (hv : v ∈ vs m B)
    {i j : ℕ} (hij : i < j) (hj : j ≤ 2^m) : gap B v i < gap B v j := by
  have hvi : v i < B^i := (mem_box.mp hv).1 i (by omega)
  have hsep : B^i * 2 ≤ B^j := calc
    B^i * 2 ≤ B^i * B := Nat.mul_le_mul_left _ hB
    _ = B^(i+1) := (pow_succ _ _).symm
    _ ≤ B^j := Nat.pow_le_pow_right (by omega) hij
  unfold gap
  omega

theorem valid_draw {m B : ℕ} {u v : Seq} (hB : 2 ≤ B)
    (hu : u ∈ us m) (hv : v ∈ vs m B) :
    Valid m (dom m B) (marks m B u v) (terminal m B v) := by
  have hbound (i : ℕ) : gap B v (expo m u i) < terminal m B v :=
    Nat.lt_succ_of_lt (gap_strict hB hv (expo_lt i) le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · have htop : v (2^m) < B^(2^m) := (mem_box.mp hv).1 _ (by omega)
    unfold terminal gap dom
    omega
  · intro i _
    have hpos : 0 < gap B v (expo m u i) := by
      have : 0 < B := by omega
      unfold gap
      positivity
    have hi := hbound i
    unfold marks
    omega
  · intro i j hij hj
    have hi := hbound i
    have hdec := gap_strict hB hv (expo_strict hu hij hj) (expo_lt i).le
    unfold marks
    omega

end
end JRP
