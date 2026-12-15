module

public import SFM.BaseFieldActivation
public import SFM.PriceTransportMixture
import Mathlib.Tactic.Positivity

/-!
# Price and scalar bounds after trial selection

The individual scores dominate both the loss in a window and the
local signed charge divided by its mesh ratio. Summation pays for
each local width once. The scalar estimate follows using the floor
on distances of distinct endpoints. These are pointwise estimates
on each calibrated input.
-/

@[expose] public section
namespace SFM.BaseField
open Finset SlabSlack PriceTransport
noncomputable section

variable {W Ω I : Type*} [Fintype W] {s : Budget.Scale}
  {p M L J a : W → ℝ} {B C U : ℝ}

/-- Input of the summation, with the score in its actual measured
form and the width used solely for comparison. -/
structure Scores (s : Budget.Scale) (p M L J a : W → ℝ) (C U B : ℝ) : Prop where
  act : ∀ w, 0 ≤ p w ∧ p w ≤ 1
  loss : ∀ w, 0 ≤ M w
  charge : ∀ w, 0 ≤ L w
  width : ∀ w, 0 ≤ J w
  mesh : ∀ w, 0 < a w ∧ a w ≤ s.p 65
  rate : 0 ≤ C
  score : ∀ w, p w * (M w + L w / a w) ≤ 8 * C * J w
  disjoint : ∑ w, J w ≤ U * B
  enlarge : 8 * C * U ≤ s.p 1
  cost : 0 ≤ B

namespace Scores
variable (h : Scores s p M L J a C U B)
include h

theorem total :
    ∑ w, p w * (M w + L w / a w) ≤ s.p 1 * B := by
  calc
    _ ≤ ∑ w, 8 * C * J w := sum_le_sum fun w _ => h.score w
    _ = 8 * C * ∑ w, J w := (mul_sum _ _ _).symm
    _ ≤ 8 * C * (U * B) := mul_le_mul_of_nonneg_left h.disjoint
      (mul_nonneg (by norm_num) h.rate)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h.enlarge h.cost

theorem total_loss : ∑ w, p w * M w ≤ s.p 1 * B := by
  apply le_trans _ h.total
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (div_nonneg (h.charge w) (h.mesh w).1.le)) (h.act w).1

theorem expected_loss (μ : Law (W → Bool))
    (hm : ∀ w, (∑ x ∈ μ.support, if x w then μ.prob x else 0) = p w)
    (loss : (W → Bool) → ℝ)
    (hl : ∀ x ∈ μ.support, loss x ≤ ∑ w, if x w then M w else 0) :
    μ.mean loss ≤ s.p 1 * B :=
  (activation_loss μ p hm M loss hl).trans h.total_loss

theorem cap : ∑ w, p w * L w ≤ s.p 66 * B := by
  calc
    _ ≤ s.p 65 * ∑ w, p w * (M w + L w / a w) := by
      rw [mul_sum]
      refine sum_le_sum fun w _ => ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (h.act w).1
      calc
        L w = a w * (L w / a w) := (mul_div_cancel₀ _ (h.mesh w).1.ne').symm
        _ ≤ _ := mul_le_mul (h.mesh w).2 (le_add_of_nonneg_left (h.loss w))
          (div_nonneg (h.charge w) (h.mesh w).1.le) (s.nn _)
    _ ≤ s.p 65 * (s.p 1 * B) := mul_le_mul_of_nonneg_left h.total (s.nn _)
    _ = _ := by rw [← mul_assoc, s.mul]; rfl

omit h in
theorem scalar_bound {d T : ℝ} (hB : 0 ≤ B)
    (hd : s.p (-32000321) ≤ d) (hT : T ≤ s.p 66 * B) :
    T / d ≤ s.p 32000387 * B := by
  rw [div_le_iff₀ ((s.positive _).trans_le hd)]
  apply hT.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (mul_nonneg (s.nn _) hB))
  rw [mul_right_comm, s.mul]
  exact le_rfl

theorem scalar {d : ℝ} (hd : s.p (-32000321) ≤ d) :
    (∑ w, p w * L w) / d ≤ s.p 32000387 * B :=
  scalar_bound h.cost hd h.cap

end Scores

/-- Combine a family of actual signed draws with the same weights as
the activation law. The mixed sample has the expected greedy change,
even if some local caps vanish. -/
theorem signed_family [DecidableEq I] {ν : Law Ω}
    (D : I → I → ℝ) (d : W → PairDraw Ω I) (M L J : W → Ω → ℝ) (B : Ω → ℝ)
    (x : I) (record : Ω → Mixture.Tag d → ℕ)
    (h : ∀ o ∈ ν.support, Scores s p (fun w => M w o) (fun w => L w o)
      (fun w => J w o) a C U (B o))
    (hv : ∀ w, (d w).Valid ν)
    (hc : ∀ w o, o ∈ ν.support → ∀ k, |(d w).coeff o k| *
      D ((d w).left o k) ((d w).right o k) ≤ L w o)
    (hz : ∀ w o, o ∈ ν.support → L w o = 0 → ∀ k, (d w).coeff o k = 0)
    (μ : Law (W → Bool)) (hm : ∀ w, (∑ v ∈ μ.support, if v w then μ.prob v else 0) = p w)
    (g : Ω → I → ℝ) (b : Ω → (W → Bool) → I → ℝ)
    (he : ∀ o ∈ ν.support, ∀ v ∈ μ.support, ∀ i,
      b o v i = g o i + ∑ w, if v w then (d w).mean o i else 0) :
    let z := Mixture.mix d (fun w _ => p w) L x record
    z.Valid ν ∧ ∀ o ∈ ν.support,
      (∀ i, z.mean o i = μ.mean (fun v => b o v i) - g o i) ∧
      (∀ k, |z.coeff o k| * D (z.left o k) (z.right o k) ≤ s.p 66 * B o) := by
  have hmix : Mixture.Valid d (fun w _ => p w) L ν :=
    ⟨hv, fun w o ho => ((h o ho).act w).1, fun w o ho => (h o ho).charge w⟩
  refine ⟨hmix.mix x record, fun o ho => ⟨fun i => ?_, fun k => ?_⟩⟩
  · exact (hmix.mean hz x record o ho i).trans
      (activation_vector μ p hm (g o) (fun w => (d w).mean o) (b o) (he o ho) i).symm
  · exact (hmix.bound D hc x record o ho k).trans (h o ho).cap

end
end SFM.BaseField
