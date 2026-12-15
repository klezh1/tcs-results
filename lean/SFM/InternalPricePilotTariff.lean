module

public import SFM.InternalPricePilotDraw

/-!
# Constant-length tariffs and excess payoffs

A positive lower bound on every pilot radius allows one common
exchange length. The numerator is then the sum of the activated
window credits and the denominator is exactly the scalar printed
with either endpoint. This remains valid for a zero denominator.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset SlabSlack
open scoped Classical
noncomputable section

namespace Weights
variable {K : Type*} [Fintype K]

theorem shifted (w : Weights K) (g : Option K → ℝ) :
    ∑ i, w.prob i * g i = g none + ∑ k, w.mass k * (g (some k) - g none) := by
  rw [Fintype.sum_option]
  simp only [prob, sub_mul, one_mul, mul_sub, sum_sub_distrib, sum_mul]
  ring

def relative (v : K → ℝ) (M : ℝ) (hv : ∀ i, 0 ≤ v i) (hm : ∑ i, v i ≤ M) :
    Weights K where
  mass := fun i => v i / M
  nn i := div_nonneg (hv i) ((sum_nonneg fun k _ => hv k).trans hm)
  bound := by
    rw [← sum_div]
    rcases ((sum_nonneg fun k _ => hv k).trans hm).eq_or_lt with ht|ht
    · rw [← ht, div_zero]
      exact zero_le_one
    · exact (div_le_iff₀ ht).mpr (by rw [one_mul]; exact hm)

theorem relative_payoff (v : K → ℝ) (M : ℝ) (hv : ∀ i, 0 ≤ v i) (hm : ∑ i, v i ≤ M)
    (g : Option K → ℝ) :
    ∑ i, (relative v M hv hm).prob i * g i =
      g none + (∑ k, v k * (g (some k) - g none)) / M := by
  rw [shifted]
  simp only [relative,div_mul_eq_mul_div,← sum_div]

end Weights

namespace PilotRoute

variable {α ι W : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
  [Fintype W] [DecidableEq W]
  (A : ι → Finset α) (f : Finset α → ℝ) (g : Option (Key α ι) → ℝ)
  (l : List W) (u : W → List (Key α ι)) (p : W → ℝ)
  (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1) {d M : ℝ}

theorem tariff_payoff (h : Tariff (site A) f (BaseField.activations p hp)
    (active l u) (fun _ => d) d M) (hl : l.Nodup) (ha : l.toFinset = univ) :
    ∑ k, h.batch.weights.prob k * g k =
      g none + (∑ w, p w * credit A f g (u w)) / (M / d) := by
  rw [Weights.shifted]
  have he (k : Key α ι) :
      h.batch.weights.mass k =
        (∑ w, p w * visits (u w) k) * amount A f k / (M / d) := by
    change charge (site A) _ _ _ _ k / M = _
    rw [charge,active_flow _ _ _ _ hl ha (BaseField.activation_marginal p hp),
      div_div_eq_mul_div]
    rfl
  simp only [he, div_mul_eq_mul_div, ← sum_div, credit, fee_visits, sum_mul,
    mul_sum, mul_assoc]
  rw [sum_comm]

end PilotRoute
end
end SFM.InternalPrice
