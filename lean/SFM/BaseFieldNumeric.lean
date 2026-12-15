module

public import SFM.BaseFieldSubdivision
public import SFM.BaseFieldDivision
public import SFM.SlabLocalPrimarySize
public import SFM.EpochCountsAmount
import Mathlib.Tactic.Positivity

/-!
# Simultaneous cost of the primary probes

There are two choices of parity and two pressure modes at each
direction and contact scale. The charge sums only over occupied
families, uniformly in the probes selected by the measurements.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset InformationCost BaseField BaseField.Windows FilterMesh PermutationClock
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n d : ℕ} {V : Type} [Fintype V]

theorem subdivision_listed (h : Large s n) {M : FiniteMenu.Global n} (hM : M.Sized) :
    FiniteMenu.Listed M.numbers ((subdivision s n:ℝ)^2) := by
  have hn := (show 0 < 32 by decide).trans_le h.hn
  exact ⟨_,M.fraction ((Nat.pow_le_pow_left (subdivision_bound h) 2).trans
    (hM.finite_power (by decide) hn)) (Nat.succ_pos _),by simp⟩

def probeCost (s : Budget.Scale) (n d : ℕ) :=
  256 * groupFactor n 1 * s.p 3 * (4 * contactFactor d * s.p 10)

theorem probeCost_nn (s : Budget.Scale) (n d : ℕ) : 0 ≤ probeCost s n d := by
  have hh := groupFactor_nonneg n zero_le_one
  have hp := contactFactor_pos d
  have ht := s.positive 3
  have hu := s.positive 10
  unfold probeCost
  positivity

variable (h : Large s n) (hr : Room s V d)
include h hr

theorem probeCost_le : probeCost s n d ≤ s.p 17 := by
  have hb : (256:ℝ) ≤ (overhead n:ℝ) := by
    exact_mod_cast (show 256 ≤ 2^20 by decide).trans (overhead_min n)
  have hu := hb.trans h.unit_cost
  have hh := h.harmonic.trans (h.cost _ (by decide))
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hu hh
    (groupFactor_nonneg n zero_le_one) (s.nn _)) (s.nn 3)
  have hk : 4 ≤ s.p 1 := (by norm_num : (4:ℝ) ≤ 256).trans hu
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hk hr.contactFactor_le
    (contactFactor_pos d).le (s.nn _)) (s.nn 10)
  have ht := mul_le_mul h₁ h₂
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (contactFactor_pos d).le) (s.nn 10))
    (mul_nonneg (mul_nonneg (s.nn _) (s.nn _)) (s.nn _))
  simp only [s.mul] at ht
  exact ht

namespace Design.Division
variable (m : Window V d → Option (Mark n))

theorem active_le : (Fintype.card (Active m) : ℝ) ≤ s.p 3 := by
  have ht := Nat.cast_le (α := ℝ) |>.mpr (card m)
  push_cast at ht
  have hh : (Fintype.card (ContactIndex n):ℝ) ≤ (overhead n:ℝ) := by
    exact_mod_cast (Fintype.card_fin _).le.trans (h.clog (show 2 ≤ 64 by decide))
  have hu : (2:ℝ) ≤ s.p 1 := (show (2:ℝ) ≤ overhead n by
    exact_mod_cast (show 2 ≤ 2^20 by decide).trans (overhead_min n)).trans h.unit_cost
  refine ht.trans ?_
  rw [← mul_assoc, mul_comm _ (2:ℝ)]
  have hx := mul_le_mul hr.directions (mul_le_mul (hh.trans h.unit_cost) hu
    (by norm_num) (s.nn _)) (by positivity) (s.nn _)
  rw [s.mul,s.mul] at hx
  exact hx

theorem total_cost : 2 * ∑ _i : Active m, probeCost s n d ≤ s.p 32 := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hh := mul_le_mul (active_le h hr m) (probeCost_le h hr) (probeCost_nn s n d) (s.nn _)
  rw [s.mul] at hh
  have hu := s.step_le (show (20:ℤ) < 32 by decide)
  linarith only [show (Fintype.card (Active m):ℝ) * probeCost s n d ≤ s.p 20 from hh,
    hu, s.nn 20]

end Design.Division
end
end SFM.LiveProgress.Reset
