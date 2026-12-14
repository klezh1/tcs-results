module

public import JRP.Upper.Defs

/-!
Dyadic ancestor endpoints under a split into blocks of length `2^s`.
A level at most `s` stays within the original block. A level `s+e`
selects the last date of a block at level `e` in the shorter calendar.
-/

@[expose] public section

namespace JRP.Upper

/-- The last date of block `j` in the zero-based calendar. -/
def bd (s j : ℕ) : ℕ := (j+1)*2^s - 1

theorem bd_succ (s j : ℕ) : bd s j + 1 = (j+1)*2^s := by
  unfold bd
  exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _))

theorem bd_div (s j : ℕ) : bd s j / 2^s = j := by
  have h := bd_succ s j
  have hp := Nat.two_pow_pos s
  rw [Nat.succ_mul] at h
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]
    omega

theorem anc_self (h b : ℕ) : Anc h b b :=
  ⟨0, Nat.zero_le _, by simp⟩

theorem anc_ge {h b t : ℕ} (ha : Anc h b t) : b ≤ t := by
  obtain ⟨e, _, he⟩ := ha
  rw [Nat.succ_mul] at he
  have hb := Nat.lt_div_mul_add (a := b) (Nat.two_pow_pos e)
  omega

private theorem endpoint_le {h b e : ℕ} (hb : b < 2^h) (he : e ≤ h) :
    (b / 2^e + 1) * 2^e ≤ 2^h := by
  have hdiv : b / 2^e < 2^(h-e) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.pow_sub_mul_pow _ he]
    exact hb
  exact (Nat.mul_le_mul_right _ hdiv).trans_eq (Nat.pow_sub_mul_pow _ he)

theorem anc_lt {h b t : ℕ} (hb : b < 2^h) (ha : Anc h b t) : t < 2^h := by
  obtain ⟨e, he, ht⟩ := ha
  exact ht.trans_le (endpoint_le hb he)

/-- A fine endpoint is the sum of a block offset and a local endpoint. -/
private theorem endpoint_fine {e s : ℕ} (he : e ≤ s) (b : ℕ) :
    (b / 2^e + 1) * 2^e =
      b / 2^s * 2^s + (b % 2^s / 2^e + 1) * 2^e := by
  let j := b / 2^s
  have hb : 2^e * (2^(s-e) * j) + b % 2^s = b := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2^e), Nat.pow_sub_mul_pow _ he]
    exact Nat.div_add_mod _ _
  have hd : b / 2^e = 2^(s-e) * j + b % 2^s / 2^e :=
    (congrArg (· / 2^e) hb.symm).trans (Nat.mul_add_div (Nat.two_pow_pos _) _ _)
  rw [hd, Nat.add_assoc, Nat.add_mul, Nat.mul_right_comm (2^(s-e)) j,
    Nat.pow_sub_mul_pow _ he, Nat.mul_comm (2^s)]

private theorem endpoint_block {e s b t : ℕ} (he : e ≤ s)
    (ht : t + 1 = (b / 2^e + 1) * 2^e) : t / 2^s = b / 2^s := by
  rw [endpoint_fine he] at ht
  have hp : 0 < (b % 2^s / 2^e + 1) * 2^e := by positivity
  have hu := endpoint_le (Nat.mod_lt b (Nat.two_pow_pos s)) he
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]
    omega

private theorem endpoint_coarse (s e b : ℕ) :
    (b / 2^(s+e) + 1) * 2^(s+e) = (b / 2^s / 2^e + 1) * 2^e * 2^s := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2^e)]

private theorem local_div {s t : ℕ} (ht : t < 2^s) (j : ℕ) :
    (j*2^s + t) / 2^s = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt ht, Nat.zero_add]

theorem anc_fine {u s b j t : ℕ} (ht : t+1 < 2^s) (ha : Anc (u+s) b (j*2^s+t)) :
    j = b / 2^s ∧ Anc s (b % 2^s) t := by
  obtain ⟨e, _, h⟩ := ha
  rcases le_total e s with he | he
  · have hj := endpoint_block he h
    rw [local_div (Nat.lt_of_succ_lt ht)] at hj
    rw [endpoint_fine he, hj, Nat.add_assoc] at h
    exact ⟨hj, e, he, Nat.add_left_cancel h⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_assoc, endpoint_coarse] at h
    have hd := congrArg (· / 2^s) h
    rw [local_div ht, Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at hd
    rw [← hd] at h
    omega

theorem anc_boundary {u s b k : ℕ} (ha : Anc (u+s) b (bd s k)) :
    Anc u (b / 2^s) k := by
  obtain ⟨e, heu, h⟩ := ha
  rcases le_total e s with he | he
  · have hj := endpoint_block he h
    rw [bd_div] at hj
    rw [hj]
    exact anc_self _ _
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [bd_succ, endpoint_coarse] at h
    exact ⟨i, by omega, Nat.mul_right_cancel (Nat.two_pow_pos _) h⟩

theorem anc_lift_fine {u s b t : ℕ} (ha : Anc s (b % 2^s) t) :
    Anc (u+s) b (b / 2^s * 2^s + t) := by
  obtain ⟨e, he, ht⟩ := ha
  exact ⟨e, by omega, by rw [endpoint_fine he, Nat.add_assoc, ht]⟩

theorem anc_lift_boundary {u s b k : ℕ} (ha : Anc u (b / 2^s) k) :
    Anc (u+s) b (bd s k) := by
  obtain ⟨e, he, hk⟩ := ha
  exact ⟨s+e, by omega, by rw [bd_succ, endpoint_coarse, hk]⟩

end JRP.Upper
