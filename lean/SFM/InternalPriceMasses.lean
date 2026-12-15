module

public import SFM.InternalPriceReference
public import SFM.FiniteMenuBind
public import SFM.FiniteMenuMass
import Mathlib.Tactic.FieldSimp

/-!
# Ratio policies with a hard cap and an explicit discard outcome

Use the menu's bounded-ratio convention to implement the discard test.
Only if the total fits under its cap is the second sampler reached with
positive probability. There is no query for checking the sign or for
the null outcome. The identity below holds for every payoff, including
observations of whether the final coordinate exists.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels FiniteMenu FiniteMenu.Simulation MeasuredSample
open scoped Classical
noncomputable section

variable {K Q : Type} [Fintype K] {F : Finset (Form Q)} {h : List Q}
  (f : K → Form Q) (B : Form Q)
  (hf : masses f ⊆ F) (hB : B ∈ F) (sf : ∀ i, (f i).Supported h) (sB : B.Supported h)

/-- One signal decides whether to return a coordinate at all. The
remaining signals sample a coordinate by its absolute price. -/
def capped : Tree (menu F) (Option K) h 0 (Fintype.card K + 1) :=
  .signal (coin (total_mem hf univ) hB (total_supported sf univ) sB) fun b =>
    if b then FiniteMenu.sample f F hf sf else .output none

variable [Fintype Q] (x : Q → ℝ)

theorem capped_payoff (hx : ∀ i, 0 ≤ (f i).eval x)
    (w : Weights K)
    (hw : ∀ i, w.mass i =
      if B.eval x < ∑ j, (f j).eval x then 0 else (f i).eval x / B.eval x)
    (g : Option K → ℝ) :
    payoff (menu F) x g (capped f B hf hB sf sB) =
      ∑ i, w.prob i * g i := by
  simp only [capped, payoff, Kernels.mix, ite_true, Bool.false_eq_true, ite_false]
  rw [sample_payoff f F hf sf x hx g]
  simp only [menu, coin, Ratio.prob, eval_total, Fintype.sum_option, Weights.prob]
  let t := ∑ i, (f i).eval x
  have ht : 0 ≤ t := sum_nonneg fun i _ => hx i
  by_cases ho : B.eval x < t
  · have hw0 (i : K) : w.mass i = 0 := (hw i).trans (ite_eq_left ho)
    simp [hw0, t, not_le.mpr ho]
  have hlo := le_of_not_gt ho
  have hw' (i : K) : w.mass i = (f i).eval x / B.eval x :=
    (hw i).trans (ite_eq_right ho)
  simp only [hw', ← sum_div, div_mul_eq_mul_div]
  by_cases hz : t = 0
  · have hs (i : K) : (f i).eval x = 0 :=
      le_antisymm ((single_le_sum (f := fun i => (f i).eval x)
        (fun j _ => hx j) (mem_univ i)).trans hz.le) (hx i)
    simp [hs]
  have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
  have hc' := hp.trans_le hlo
  rw [ite_eq_left ⟨ht,hc',hlo⟩, ite_eq_left hp]
  change t / B.eval x * (_ / t) + _ = _
  field_simp
  ring

/-- Removing the discard stage recovers a normalized draw, including
the case of an empty positive support. -/
theorem ordinary_payoff (hx : ∀ i, 0 ≤ (f i).eval x)
    (w : Weights K) (hw : ∀ i, w.mass i = (f i).eval x / ∑ j, (f j).eval x)
    (g : Option K → ℝ) :
    payoff (menu F) x g (FiniteMenu.sample f F hf sf) = ∑ i, w.prob i * g i := by
  rw [sample_payoff f F hf sf x hx g, Fintype.sum_option]
  simp only [Weights.prob, hw, div_mul_eq_mul_div, ← sum_div]
  split
  · next hp => rw [div_self hp.ne', sub_self, zero_mul, zero_add]
  · next hn =>
    have hz := le_antisymm (le_of_not_gt hn) (sum_nonneg fun i _ => hx i)
    simp [hz]

end
end SFM.InternalPrice
