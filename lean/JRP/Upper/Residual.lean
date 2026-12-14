module

public import JRP.Upper.Blocks
public import JRP.Upper.Subadd

/-!
Removing a cap from either end of a calendar. Each step preserves the
old residual and adds only the amount that exceeds the remaining cap.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {g : Series ι}

theorem sum_ico_head {n T : ℕ} (hn : n < T) (f : ℕ → ℕ) :
    ∑ t ∈ Ico n T, f t = f n + ∑ t ∈ Ico (n+1) T, f t := by
  have h : Ico n T = insert n (Ico (n+1) T) := by
    ext t
    simp only [mem_insert, mem_Ico]
    omega
  rw [h, sum_insert (by simp)]

theorem prefix_le (K : ℕ) (x : Table ι) (t : ℕ) (i : ι) : prefixRes K x t i ≤ x t i := by
  simp only [prefixRes, excess, cap, Pi.add_apply]
  omega

theorem suffix_le (T K : ℕ) (x : Table ι) (t : ℕ) (i : ι) :
    suffixRes T K x t i ≤ x t i := by
  simp only [suffixRes, excess, cap, Pi.add_apply]
  omega

theorem prefix_total (T K : ℕ) (x : Table ι) (i : ι) :
    total T (prefixRes K x) i = total T x i - K := by
  induction T with
  | zero => simp [total, mass]
  | succ n ih =>
    simp only [total, mass, sum_range_succ] at ih ⊢
    simp only [prefixRes, excess, cap, Pi.add_apply, mass] at ih ⊢
    omega

theorem suffix_total (T K : ℕ) (x : Table ι) (i : ι) :
    total T (suffixRes T K x) i = total T x i - K := by
  have scan (n : ℕ) (hn : n ≤ T) :
      total n (suffixRes T K x) i + (mass x (Ico n T) i - K) = total T x i - K := by
    induction n with
    | zero => simp [total, mass, Nat.Ico_zero_eq_range]
    | succ n ih =>
      specialize ih (by omega)
      unfold total mass at ih ⊢
      rw [sum_ico_head hn] at ih
      rw [sum_range_succ]
      simp only [suffixRes, excess, cap, Pi.add_apply, mass] at ih ⊢
      omega
  simpa [mass] using scan T le_rfl

theorem local_chrono [DecidableEq ι] (hg : Chrono g) (s j : ℕ) : Chrono (localG s g j) := by
  refine ⟨fun t => hg.ok _, ?_⟩
  intro a b hab A B hAB
  exact hg.inc (Nat.add_le_add_left hab (j*2^s)) hAB

theorem edge_chrono [DecidableEq ι] (hg : Chrono g) (s : ℕ) : Chrono (edgeG s g) := by
  refine ⟨fun j => hg.ok _, ?_⟩
  intro a b hab A B hAB
  have h : bd s a ≤ bd s b :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hab)) _
  exact hg.inc h hAB

/-- The moving cap stays priced at date zero. Each overflow is charged at
the date that added it, so the two-date comparison telescopes. -/
theorem prefix_price [Fintype ι] [DecidableEq ι] (hg : Chrono g) (T K : ℕ) (x : Table ι) :
    lov (g 0) (cap K (mass x (range T))) + frac T g (prefixRes K x) ≤ frac T g x := by
  induction T with
  | zero =>
    have h : cap K (mass x (range 0)) = 0 := by
      funext i
      simp [cap, mass]
    rw [h, lov_zero (hg.ok 0)]
    simp [frac]
  | succ n ih =>
    have heq : cap K (mass x (range (n+1))) = cap K (cap K (mass x (range n)) + x n) := by
      funext i
      simp only [cap, mass, sum_range_succ, Pi.add_apply]
      omega
    have hcap (i : ι) : cap K (mass x (range n)) i ≤ K := min_le_left _ _
    have hs := cap_pair hg (Nat.zero_le n) hcap (x n)
    rw [← heq] at hs
    simp only [frac, sum_range_succ, prefixRes] at ih ⊢
    omega

end
end JRP.Upper
