module

public import SFM.CenterUpdateOuterEdge

/-!
# A live support protects nearby ordinary marginal differences

The public greedy check for the distinguished support applies to all
pairs on its exterior, including fixed labels by the endpoint checks.
For nearby birth means the resulting additive error is small compared
to the radius used in the density potential.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget EpochCounts LiveProgress
open scoped Classical
noncomputable section

variable {V L Ω : Type} [Fintype V] [Fintype L] [Fintype Ω] {s : Scale} {n : ℕ}
    {E : Host.Epoch s n V L Ω} {R T : E.Row} {Z : Finset V}

namespace Watch
variable (W : E.Watch R T Z)

theorem quiet_slot {i j : V} (hi : i ∈ W.current.G.outside E.slot)
    (hj : j ∈ W.current.G.outside E.slot) :
    |(W.current.now.p i - W.current.birth.p i) - (W.current.now.p j - W.current.birth.p j)| ≤
      16 * s.p (-4) * W.current.coeff.direct (W.current.G.factor E.slot) i j := by
  have hk := (s.nn _).trans W.high_slot.1.le
  by_cases hj' : j = E.B.lo ∨ j = E.B.hi
  · exact exempt E.coefficients E.endpoints T.ends T.fresh hk hj'
  by_cases hi' : i = E.B.lo ∨ i = E.B.hi
  · rw [abs_sub_comm,(W.current.coeff.direct_pseudo hk).symm]
    exact exempt E.coefficients E.endpoints T.ends T.fresh hk hi'
  push Not at hi' hj'
  have h₀ : i ∉ T.stack.support E.slot.1 T.t :=
    fun h => (mem_compl.mp (W.full_slot.symm ▸ h)) hi
  have h₁ : j ∉ T.stack.support E.slot.1 T.t :=
    fun h => (mem_compl.mp (W.full_slot.symm ▸ h)) hj
  have hh := E.B.clear E.X E.μ T.ν E.D T.P E.birth T.t T.half T.valid E.separated
    E.slot.1 i h₀ j h₁ hi'.1 hi'.2 hj'.1 hj'.2
  exact hh.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (s.nn _) (by norm_num))
    ((W.current.coeff.direct_pseudo hk).nonneg _ _))

omit [Fintype V] in
theorem near_base (u : Visit V Ω) (A : Coefficients s u) {i j : V}
    (ha : |u.p i - u.p j| ≤ s.p (-960000)) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 2 * s.p (-960000)) :
    A.direct r i j ≤ 8 * s.p (-960000) := by
  have hd := u.d_le i j
  have hx : discount s (u.d i j) ≤ s.p (-960000) := by
    refine ((min_le_right _ _).trans (min_le_left _ _) :
      discount s (u.d i j) ≤ s.p (-16000256) * Real.sqrt (u.d i j)).trans ?_
    exact (mul_le_of_le_one_right (s.nn _) (Real.sqrt_le_one.mpr hd)).trans (s.mono (by decide))
  have h₁ := (A.hi i).trans (s.mono (show (-15872000 : ℤ) ≤ -960000 by decide))
  have h₂ := (A.hi j).trans (s.mono (show (-15872000 : ℤ) ≤ -960000 by decide))
  have hab : |A.a i - A.a j| ≤ s.p (-960000) :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (A.nn j)).trans h₁,(sub_le_self _ (A.nn i)).trans h₂⟩
  unfold Coefficients.direct Coefficients.base edge offset
  linarith only [hx,weight_upper (a := A.a i) (b := A.a j) (u.d_pseudo.nonneg i j),hab,
    (mul_le_of_le_one_right (A.nn i) hd).trans h₁, ha,(mul_le_of_le_one_right hr hd).trans hr',
    s.nn (-960000)]

theorem nearby_slot {i j : V} (hi : i ∈ W.current.G.outside E.slot)
    (hj : j ∈ W.current.G.outside E.slot)
    (ha : |W.current.birth.p i - W.current.birth.p j| ≤ s.p (-960000)) :
    |(W.current.now.p i - W.current.birth.p i) - (W.current.now.p j - W.current.birth.p j)| ≤
      s.p (-960000) / 32 := by
  have h := W.quiet_slot hi hj
  have hb := near_base W.current.birth W.current.coeff ha
    ((s.nn _).trans W.high_slot.1.le) W.high_slot.2
  refine h.trans ((mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (s.nn _))).trans ?_)
  have hx : 128 * s.p (-4) ≤ 1/32 := by
    linarith only [s.step_le (show (-4:ℤ) < -3 by decide),
      s.step_le (show (-3:ℤ) < -2 by decide),s.small (show (-2:ℤ) < 0 by decide)]
  linarith only [mul_le_mul_of_nonneg_right hx (s.nn (-960000))]

end Watch
end
end SFM.CenterUpdate.Host.Epoch
