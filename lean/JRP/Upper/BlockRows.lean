module

public import JRP.Upper.Residual

/-!
An ancestor-supported row has interior mass in just its own block.
Its remaining mass is on boundaries at or after that block. Either the
two parts can jointly pay for immediate service at the block boundary,
or one of the two residual rows retains enough mass for recursion.
-/

@[expose] public section
namespace JRP.Upper
open Finset
noncomputable section

variable {ι : Type} {x : Table ι}

private theorem bd_lt {u s j : ℕ} (hj : j < 2^u) : bd s j < 2^(u+s) := by
  rw [Nat.pow_add]
  exact (bd_succ s j).trans_le (Nat.mul_le_mul_right _ hj)

private theorem inside_legal {u s b j t : ℕ} {i : ι}
    (hj : j < 2^u) (ht : t < 2^s)
    (ha : ∀ t < 2^(u+s), 0 < x t i → Anc (u+s) b t)
    (hp : 0 < inside s x j t i) :
    j = b / 2^s ∧ Anc s (b % 2^s) t := by
  have hd : j*2^s+t < 2^(u+s) := by
    rw [Nat.pow_add]
    refine lt_of_lt_of_le (Nat.add_lt_add_left ht _) ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hj
  unfold inside at hp
  split at hp
  · next h => exact anc_fine h (ha _ hd hp)
  · simp at hp

theorem fine_legal {u s b j t K : ℕ} {i : ι}
    (hj : j < 2^u) (ht : t < 2^s)
    (ha : ∀ t < 2^(u+s), 0 < x t i → Anc (u+s) b t)
    (hp : 0 < prefixRes K (inside s x j) t i) :
    j = b / 2^s ∧ Anc s (b % 2^s) t :=
  inside_legal hj ht ha (hp.trans_le (prefix_le _ _ _ _))

theorem border_legal {u s b j K : ℕ} {i : ι}
    (hj : j < 2^u) (ha : ∀ t < 2^(u+s), 0 < x t i → Anc (u+s) b t)
    (hp : 0 < suffixRes (2^u) K (border s x) j i) :
    Anc u (b / 2^s) j :=
  anc_boundary (ha _ (bd_lt hj) (hp.trans_le (suffix_le _ _ _ _ _)))

/-- In one block, the masked last interior column is replaced by its boundary. -/
private theorem one_block (s j : ℕ) (x : Table ι) (i : ι) :
    (∑ t ∈ range (2^s), x (j*2^s+t) i) =
      total (2^s) (inside s x j) i + border s x j i := by
  let p := 2^s - 1
  have hp : p + 1 = 2^s := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have hd : j*2^s+p = bd s j := by
    unfold bd
    rw [Nat.succ_mul, Nat.add_sub_assoc (Nat.two_pow_pos s)]
  have hin : (∑ t ∈ range p, x (j*2^s+t) i) =
      ∑ t ∈ range p, inside s x j t i := by
    apply sum_congr rfl
    intro t ht
    have h := mem_range.mp ht
    rw [inside, ite_eq_left (show t+1 < 2^s by omega)]
  have hz : inside s x j p i = 0 := by simp [inside, hp]
  unfold total mass
  rw [show range (2^s) = range (p+1) from congrArg range hp.symm,
      sum_range_succ, sum_range_succ, hz, add_zero, hin, hd]
  rfl

private theorem all_blocks (n s : ℕ) (x : Table ι) (i : ι) :
    total (n*2^s) x i =
      (∑ j ∈ range n, total (2^s) (inside s x j) i) + total n (border s x) i := by
  induction n with
  | zero => simp [total, mass]
  | succ n ih =>
    have h : total ((n+1)*2^s) x i =
        total (n*2^s) x i + ∑ t ∈ range (2^s), x (n*2^s+t) i := by
      rw [Nat.succ_mul]
      exact sum_range_add _ _ _
    have hb : total (n+1) (border s x) i =
        total n (border s x) i + border s x n i := sum_range_succ _ _
    rw [h, ih, one_block, sum_range_succ, hb]
    omega

/-- Interior columns in other blocks and boundaries before the release
block have zero mass. -/
private theorem row_split {u s b : ℕ} {i : ι}
    (hb : b < 2^(u+s)) (ha : ∀ t < 2^(u+s), 0 < x t i → Anc (u+s) b t) :
    total (2^(u+s)) x i = total (2^s) (inside s x (b / 2^s)) i + total (2^u) (border s x) i ∧
    mass (border s x) (Ico (b / 2^s) (2^u)) i = total (2^u) (border s x) i := by
  have hb' : b / 2^s < 2^u := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact hb
  constructor
  · rw [Nat.pow_add, all_blocks]
    refine congrArg (· + total (2^u) (border s x) i) ?_
    apply sum_eq_single_of_mem _ (mem_range.mpr hb')
    intro j hj hne
    unfold total mass
    apply sum_eq_zero
    intro t ht
    exact Nat.eq_zero_of_not_pos fun hp =>
      hne (inside_legal (mem_range.mp hj) (mem_range.mp ht) ha hp).1
  · apply sum_subset (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2)
    intro j hj hne
    refine Nat.eq_zero_of_not_pos fun hp => hne (mem_Ico.mpr ⟨?_, mem_range.mp hj⟩)
    exact anc_ge (anc_boundary (ha _ (bd_lt (mem_range.mp hj)) hp))

theorem row_cases {u s b a K : ℕ} {i : ι}
    (hb : b < 2^(u+s)) (ha : ∀ t < 2^(u+s), 0 < x t i → Anc (u+s) b t)
    (hx : (a+2)*K ≤ total (2^(u+s)) x i) :
    K ≤ direct u s K x (b / 2^s) i ∨
    a*K ≤ total (2^s) (prefixRes K (inside s x (b / 2^s))) i ∨
    a*K ≤ total (2^u) (suffixRes (2^u) K (border s x)) i := by
  obtain ⟨hs, hr⟩ := row_split hb ha
  rw [hs, Nat.add_mul, Nat.two_mul] at hx
  rw [prefix_total, suffix_total]
  simp only [direct, excess, Pi.add_apply, cap, hr]
  unfold total at hx ⊢
  omega

end
end JRP.Upper
