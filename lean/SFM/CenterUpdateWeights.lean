module

public import SFM.CenterUpdateTilt

/-!
# The residual bounds for arbitrary within-atom probability weights

A choice of leaders suffices for the price argument. The more general
version of the update lemma follows by charging the difference between
any weighted average and the leader to the internal contrast.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset Budget
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] (P : H.Active α)

structure Weights where
  mass : P.Index → α → ℝ
  nonneg : ∀ i, ∀ x ∈ P.members i, 0 ≤ mass i x
  total : ∀ i, ∑ x ∈ P.members i, mass i x = 1

namespace Weights
variable {P} (W : P.Weights)

def mean (i : P.Index) := ∑ x ∈ P.members i, W.mass i x * H.e (P.vertex x)

theorem difference (i : P.Index) : |W.mean i - P.residual i| ≤ 9*s.p (-32608000) := by
  have he : W.mean i - P.residual i =
      ∑ x ∈ P.members i, W.mass i x * (H.e (P.vertex x) - P.residual i) := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,W.total,one_mul]
    rfl
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (x : α) (hx : x ∈ P.members i) :
      |W.mass i x * (H.e (P.vertex x) - P.residual i)| ≤
      W.mass i x * (9 * s.p (-32608000)) := by
    rw [abs_mul,abs_of_nonneg (W.nonneg _ _ hx)]
    exact mul_le_mul_of_nonneg_left (P.internal hx (P.inside i)) (W.nonneg _ _ hx)
  refine (sum_le_sum hh).trans_eq ?_
  rw [← sum_mul,W.total,one_mul]

theorem pair (i j : P.Index) :
    |W.mean i - W.mean j| ≤ |P.residual i - P.residual j| + 18*s.p (-32608000) := by
  have hh := W.difference j
  rw [abs_sub_comm] at hh
  linarith only [abs_sub_le (W.mean i) (P.residual i) (W.mean j),
    abs_sub_le (P.residual i) (P.residual j) (W.mean j),W.difference i,hh]

theorem internal_slack {D : ℝ} (h : s.p (-32000320) ≤ D) :
    18*s.p (-32608000) ≤ s.p (-3) / 2 * D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_nonneg (s.nn _) (by norm_num)))
  rw [div_mul_eq_mul_div,s.mul]
  change _ ≤ s.p (-32000323) / 2
  linarith only [s.step_le (show (-32608000 : ℤ) < -32607999 by decide),
    s.step_le (show (-32607999 : ℤ) < -32000323 by decide),s.nn (-32608000)]

theorem direct (i j : P.Index) : |W.mean i - W.mean j| ≤ s.p (-3) * P.metric i j := by
  by_cases he : i = j
  · rw [he,sub_self,abs_zero,P.metric_pseudo.self,mul_zero]
  linarith only [W.pair i j,P.move i j,internal_slack (P.metric_floor he)]

theorem dummy (i : P.Index) : |W.mean i| ≤ s.p (-3) * radius (P.angular i) := by
  have ht := abs_sub_le (W.mean i) (P.residual i) 0
  rw [sub_zero,sub_zero] at ht
  linarith only [ht,W.difference i,P.dummy i,internal_slack (P.radius_floor i),s.nn (-32608000)]

theorem capped (i j : P.Index) :
    |W.mean i - W.mean j| ≤ s.p (-3) * P.cost (some i) (some j) := by
  rw [P.min_cost,mul_min_of_nonneg _ _ (s.nn _)]
  exact le_min (W.direct i j) ((abs_sub _ _).trans
    (by linarith only [W.dummy i,W.dummy j]))

theorem seam {i j : P.Index} (ht : H.treated (P.mark i) ∨ H.treated (P.mark j))
    (h : P.metric i j ≤ s.p (-31999679)/4) :
    |W.mean i - W.mean j| ≤ s.p (-32000704)/4 := by
  obtain ⟨hi,hj⟩ := H.both_free ht h
  obtain ⟨hi₀,hi₁⟩ := H.interior (P.representative i)
  obtain ⟨hj₀,hj₁⟩ := H.interior (P.representative j)
  have hh := H.birth.within H.now H.marks H.fresh (xi_small s)
    (H.mass.trans (reject_small s)) H.off hi hj hi₀ hi₁ hj₀ hj₁ H.trial.fixed
    (H.seam_birth ht h)
  rw [mul_mul_mul_comm,s.mul] at hh
  change |P.residual i - P.residual j| ≤ 9 * 2 * s.p (-32128000) at hh
  linarith only [W.pair i j,hh,s.mono (show (-32608000 : ℤ) ≤ -32128000 by decide),
    s.step_le (show (-32128000 : ℤ) < -32127999 by decide),
    s.step_le (show (-32127999 : ℤ) < -32000704 by decide),s.nn (-32128000)]

end Weights
end
end SFM.CenterUpdate.Current.Active

