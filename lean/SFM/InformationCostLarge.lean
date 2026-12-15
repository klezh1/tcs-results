module

public import SFM.RepairScale
public import SFM.FiniteMenuPaddingScale
public import SFM.EpochCountsSizes
public import SFM.PriorBoardTime
public import SFM.SparseSelection

/-!
# One size threshold for the complete controller

All size restrictions here are imposed on the padded dimension.
The query cap is still calculated at the original dimension. The
matching clock overhead is subpolynomial and is handled separately
from the fixed powers of the logarithm.
-/

@[expose] public section
namespace SFM.InformationCost
open Budget Filter Prior.Control Ticks.History RestrictionAudit
open scoped Classical
noncomputable section

variable {s : Scale} {n : ℕ}

def overhead (n : ℕ) := 2^20 * Sparse.levels (2*n)

structure Large (s : Scale) (n : ℕ) : Prop where
  actual : s.n = n
  hn : 32 ≤ n
  poly : (matchingFactor n : ℝ)^4 ≤ s.p 1
  entropy : 14 * logs n 108 ^ 3 ≤ s.p 1
  growth : (10^8 * Real.log n)^8192 ≤ s.p 1

private theorem eventually_grows (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (10^8 * Real.log n)^(d * 4) ≤ (n:ℝ)^((1:ℝ)/32000000) := by
  filter_upwards [Repair.polylog_reserve (((10:ℝ)^8)^d) (by positivity) d] with n h
  rw [pow_mul,mul_pow]
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 64)).trans h.2

namespace Large

theorem eventually : ∀ᶠ n : ℕ in atTop, ∀ s : Scale, s.n = n → Large s n := by
  filter_upwards [eventually_ge_atTop 32,EpochCounts.large_enough,large_enough 108,
    eventually_grows 2048] with n hn hp he hg
  intro s hs
  have hh : s.p 1 = (n : ℝ)^((1:ℝ) / 32000000) := by rw [Scale.p,hs,Int.cast_one]
  exact ⟨hs,hn,hp.trans_eq hh.symm,he.2.trans_eq hh.symm,hg.trans_eq hh.symm⟩

variable (h : Large s n)
include h

theorem two : 2 ≤ n := (show 2 ≤ 32 by decide).trans h.hn

theorem bounds : Bounds s (Index n) n 108 (horizon (Index n) (duration n)) :=
  load_bounds h.actual h.two h.entropy

theorem envelope : (overhead n : ℝ) ≤ 10^8 * Real.log n := by
  have ha := label_log_le (C := 0) h.two (m := 2*n) le_rfl
  have hb : Nat.clog 2 (2*n) ≤ Nat.log 2 (2*n) + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*n)).le
  have hc := Nat.cast_le (α := ℝ) |>.mpr hb
  simp only [logs,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at ha hc
  rw [overhead,Sparse.levels,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  linarith only [ha,hc,log_lower h.two]

theorem lower : (10:ℝ)^8 * Real.log n ≥ 1 := by
  linarith only [log_lower h.two]

theorem power (d : ℕ) (hd : d ≤ 8192) : (10^8 * Real.log n)^d ≤ s.p 1 :=
  (pow_le_pow_right₀ h.lower hd).trans h.growth

theorem strong : (10^8 * Real.log n)^512 ≤ s.p 1 := h.power 512 (by decide)

theorem cost (d : ℕ) (hd : d ≤ 8192) : (overhead n : ℝ)^d ≤ s.p 1 :=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) h.envelope d).trans (h.power d hd)

theorem large : 1024 ≤ s.p 1 := by
  have hw := h.power 1 (by decide)
  rw [pow_one] at hw
  linarith only [hw, log_lower h.two]

end Large

end
end SFM.InformationCost

namespace SFM.FiniteMenu.Padding

abbrev Size.Large {n : ℕ} (D : Size n) := InformationCost.Large D.scale D.m

theorem exists_large : ∃ N, ∀ n : ℕ, N ≤ n → ∃ D : Size n, D.Large := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 InformationCost.Large.eventually
  obtain ⟨K,hK⟩ := exists_size 32
  refine ⟨max N K,?_⟩
  intro n hn
  obtain ⟨D,_⟩ := hK n ((le_max_right _ _).trans hn)
  exact ⟨D,hN D.m (((le_max_left _ _).trans hn).trans D.le) D.scale rfl⟩

end SFM.FiniteMenu.Padding
