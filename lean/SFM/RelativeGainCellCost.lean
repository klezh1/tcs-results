module
public import SFM.RelativeGainCellCompile

/-!
# The menu allowance for the discrete cell report

The large-n scale assumption already suffices to bound the new query
count, without an additional asymptotic hypothesis on the number of atoms.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame.Windows.ProbeLayout
open Finset Slab InternalPrice.Rates
noncomputable section

variable (s : Budget.Scale)

private theorem up : s.n = s.p 1 ^ (32000000 : ℕ) := by
  have hp : 0 ≤ s.n := zero_le_one.trans s.one_le
  rw [Budget.Scale.p, ← Real.rpow_mul_natCast hp]
  norm_num

theorem clog_le {m : ℕ} (hm : (m : ℝ) ≤ s.n) :
    (Nat.clog 2 m : ℝ) ≤ 32000000 * (s.p 1 + 1) := by
  let k := ⌈s.p 1⌉₊
  have hk : s.p 1 ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  have hle : (m : ℝ) ≤ (2:ℝ) ^ (k * 32000000) := by
    rw [pow_mul]
    exact hm.trans ((up s).trans_le (pow_le_pow_left₀ (s.nn 1) hk _))
  have h : m ≤ 2 ^ (k * 32000000) := by exact_mod_cast hle
  have hh : (Nat.clog 2 m : ℝ) ≤ (k:ℝ) * 32000000 := by
    exact_mod_cast Nat.clog_le_of_le_pow h
  rw [mul_comm (32000000:ℝ)]
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (s.nn 1)).le (by norm_num))

theorem count (ι : Type) [Fintype ι] (hi : (Fintype.card ι : ℝ) ≤ s.n) :
    (calls ι : ℝ) ≤ allowance s := by
  have h := clog_le s hi
  unfold calls allowance
  push_cast
  have h₀ := s.step_le (show (0:ℤ) < 1 by decide)
  rw [s.pzero] at h₀
  linarith only [h, h₀, s.step_le (show (1:ℤ) < 2 by decide),
    s.step_le (show (2:ℤ) < 3 by decide), s.step_le (show (3:ℤ) < 4 by decide),
    s.step_le (show (4:ℤ) < 5 by decide), s.step_le (show (5:ℤ) < 6 by decide),
    s.step_le (show (6:ℤ) < 160000 by decide)]

variable {α ι σ : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (D : Layout α ι σ)

include D in
theorem card_atoms : (Fintype.card ι : ℝ) ≤ Fintype.card α := by
  have he := D.sum_atoms (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at he
  rw [he]
  convert sum_le_sum (s := univ) (f := fun _ : ι => (1:ℝ)) (g := fun i => ((D.A i).card:ℝ))
    (fun i _ => by exact_mod_cast card_pos.mpr (show (D.A i).Nonempty from ⟨_, D.inside i⟩))
    using 1
  simp

include D in
theorem within (hi : (Fintype.card α : ℝ) ≤ s.n) :
    (calls ι : ℝ) ≤ allowance s :=
  count s ι ((card_atoms D).trans hi)

theorem admissible (ι : Type) [Fintype ι] (hi : (Fintype.card ι : ℝ) ≤ s.n) :
    1 ≤ calls ι ∧ (calls ι : ℝ) ≤ s.n^2 := by
  refine ⟨by unfold calls; omega, (count s ι hi).trans ?_⟩
  rw [← power]
  exact s.mono (by decide)

end
end SFM.LiveProgress.Frame.Windows.ProbeLayout
