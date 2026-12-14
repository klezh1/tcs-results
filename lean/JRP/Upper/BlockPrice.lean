module

public import JRP.Upper.Residual

/-!
The block price inequality. Scan the blocks from right to left, carrying
only the capped mass of the remaining boundary columns. After each merge
with a fine block, monotonicity lets us retain just this boundary mass.
-/

@[expose] public section

namespace JRP.Upper
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : Series ι}

/-- Replace the zero padding of the fine calendar by the price of the
boundary column. This also works for a block of length one. -/
private theorem one_block (hg : Chrono g) (s j : ℕ) (x : Table ι) :
    frac (2^s) (localG s g j) (inside s x j) + lov (edgeG s g j) (border s x j) =
      ∑ t ∈ range (2^s), lov (g (j*2^s+t)) (x (j*2^s+t)) := by
  let m := 2^s - 1
  have hm : m+1 = 2^s := Nat.sub_add_cancel (Nat.two_pow_pos s)
  have hb : bd s j = j*2^s + m := by
    have h := bd_succ s j
    rw [Nat.succ_mul] at h
    omega
  have split (f : ℕ → ℕ) :
      ∑ t ∈ range (2^s), f t = (∑ t ∈ range m, f t) + f m := by
    rw [← hm, sum_range_succ]
  have hz : inside s x j m = 0 := by simp [inside, hm]
  have hi : (∑ t ∈ range m, lov (localG s g j t) (inside s x j t)) =
      ∑ t ∈ range m, lov (g (j*2^s+t)) (x (j*2^s+t)) := by
    refine sum_congr rfl fun t ht => ?_
    have ht' : t+1 < 2^s := (Nat.succ_lt_succ (mem_range.mp ht)).trans_eq hm
    simp only [localG, inside, ite_eq_left ht']
  unfold frac edgeG border
  rw [split, split, hi, hz, lov_zero ((local_chrono hg s j).ok m), Nat.add_zero, hb]

private theorem regroup (hg : Chrono g) (n s : ℕ) (x : Table ι) :
    (∑ j ∈ range n, (frac (2^s) (localG s g j) (inside s x j) +
      lov (edgeG s g j) (border s x j))) = frac (n*2^s) g x := by
  induction n with
  | zero => simp [frac]
  | succ n ih =>
    rw [sum_range_succ, ih, one_block hg, Nat.succ_mul]
    unfold frac
    rw [sum_range_add]

/-- At dates `a ≤ b ≤ c`, the fine cap `p` is priced at the start `a`,
the current boundary `y` at `b`, and the future boundary cap `w` at `c`.
Issue both excess vectors at `b` and carry the new boundary cap `z` at `a`. -/
private theorem pay_step (hg : Chrono g) {a b c K P F : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {p y w z : Vec ι} (hp : ∀ i, p i ≤ K) (hz : z = cap K (y+w))
    (hf : lov (g a) p + P ≤ F) :
    lov (g a) z + (P + lov (g b) (excess K (y+w)) + lov (g b) (excess K (p+z))) ≤
      F + lov (g b) y + lov (g c) w := by
  have hkeep (i : ι) : z i ≤ cap K (p+z) i := by
    rw [hz]
    simp only [cap, Pi.add_apply]
    omega
  have hs : lov (g b) z + lov (g b) (excess K (y+w)) = lov (g b) (y+w) := by
    rw [hz, lov_split (hg.ok b)]
  have ha := lov_add (hg.ok b) y w
  have he := lov_earlier hg hbc w
  have hm := lov_mono (hg.ok a) hkeep
  have hc := cap_pair hg hab hp z
  omega

theorem block_price (hg : Chrono g) (u s K : ℕ) (x : Table ι) :
    (∑ j ∈ range (2^u), frac (2^s) (localG s g j) (prefixRes K (inside s x j))) +
      frac (2^u) (edgeG s g) (suffixRes (2^u) K (border s x)) +
      frac (2^u) (edgeG s g) (direct u s K x) ≤ frac (2^(u+s)) g x := by
  let R (j : ℕ) := cap K (mass (border s x) (Ico j (2^u)))
  let C (j : ℕ) := lov (g (j*2^s)) (R j)
  have step (j : ℕ) (hj : j ∈ range (2^u)) :
      C j + (frac (2^s) (localG s g j) (prefixRes K (inside s x j)) +
        lov (edgeG s g j) (suffixRes (2^u) K (border s x) j) +
        lov (edgeG s g j) (direct u s K x j)) ≤
      frac (2^s) (localG s g j) (inside s x j) + lov (edgeG s g j) (border s x j) +
        C (j+1) := by
    have hr : R j = cap K (border s x j + R (j+1)) := by
      funext i
      simp only [R, cap, mass, Pi.add_apply, sum_ico_head (mem_range.mp hj)]
      omega
    have hab : j*2^s ≤ bd s j := by
      have h := bd_succ s j
      have hp := Nat.two_pow_pos s
      rw [Nat.succ_mul] at h
      omega
    have hbc : bd s j ≤ (j+1)*2^s := (Nat.le_succ _).trans_eq (bd_succ s j)
    have hf := prefix_price (local_chrono hg s j) (2^s) K (inside s x j)
    rw [show localG s g j 0 = g (j*2^s) by simp [localG]] at hf
    exact pay_step hg hab hbc (p := cap K (mass (inside s x j) (range (2^s))))
      (fun _ => min_le_left _ _) hr hf
  have hall := sum_le_sum step
  have hz : C (2^u) = 0 := by
    have hr : R (2^u) = 0 := by funext i; simp [R, cap, mass]
    unfold C
    rw [hr, lov_zero (hg.ok _)]
  have htel := (sum_range_succ' C (2^u)).symm.trans (sum_range_succ C (2^u))
  rw [hz] at htel
  have hcost := regroup hg (2^u) s x
  simp only [sum_add_distrib] at hall hcost
  rw [Nat.pow_add, ← hcost]
  unfold frac at hall ⊢
  omega

end
end JRP.Upper
