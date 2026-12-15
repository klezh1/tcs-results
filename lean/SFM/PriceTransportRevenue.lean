module

public import SFM.PriceTransportRoute
public import SFM.Transport

/-!
# A lower bound on a measured transport cap

A signed pair of cost at most B has scalar product at most B with
any feasible dual potential. Consequently a biased approximation to
a zero-total vector still pays for its transport value, up to the
bias multiplied by the distance to the dummy.
-/

@[expose] public section
namespace SFM.PriceTransport.PairDraw
open Finset Slab SlabSlack Transport
noncomputable section

variable {Ω I : Type*} [Fintype I] [DecidableEq I]
  {o : Ω} {d : PairDraw Ω I} {D : I → I → ℝ} {B : ℝ}

theorem dot_value (z : I → ℝ) (j : Fin d.n) :
    ∑ i, z i * d.value o j i = (z (d.left o j) - z (d.right o j)) * d.coeff o j := by
  simp only [value,signedPair,mul_sub,mul_ite,mul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,↓reduceIte,sub_mul]

theorem dot_bound (hd : d.Valid (point o))
    (hc : ∀ j, |d.coeff o j| * D (d.left o j) (d.right o j) ≤ B)
    {z : I → ℝ} (hz : ∀ i j, |z i - z j| ≤ D i j) :
    ∑ i, z i * d.mean o i ≤ B := by
  simp only [mean, mul_sum, mul_left_comm (z _) (d.prob _ _)]
  rw [sum_comm]
  calc
    _ ≤ ∑ j, d.prob o j * B := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum, dot_value]
      refine mul_le_mul_of_nonneg_left ?_ (hd.nn o (by simp) j)
      refine (le_abs_self _).trans ?_
      rw [abs_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left (hz _ _) (abs_nonneg _)).trans (hc j)
    _ = B := by rw [← sum_mul, hd.norm o (by simp), one_mul]

theorem pays (hd : d.Valid (point o))
    (hc : ∀ j, |d.coeff o j| * D (d.left o j) (d.right o j) ≤ B)
    (hD : ∀ i j, 0 ≤ D i j) {p : I → ℝ} (hp : ∑ i, p i = 0)
    {a : I} {R : ℝ} (hr : ∀ i, D i a ≤ R) :
    W D p ≤ B + R * ∑ i, |p i - d.mean o i| := by
  obtain ⟨z,hz,h⟩ := (W_isGreatest hD hp).1
  let y (i : I) := z i - z a
  have hy : ∀ i j, |y i-y j| ≤ D i j := by
    intro i j
    rw [show y i - y j = z i - z j from sub_sub_sub_cancel_right _ _ _]
    exact hz _ _
  have hn : ∑ i, y i * p i = ∑ i, z i * p i := by
    simp only [y,sub_mul,sum_sub_distrib, ← mul_sum,hp,mul_zero,sub_zero]
  rw [h, ← hn]
  calc
    _ = (∑ i, y i * d.mean o i) + ∑ i, y i * (p i - d.mean o i) := by
      simp only [mul_sub,sum_sub_distrib,add_sub_cancel]
    _ ≤ _ := by
      refine add_le_add (dot_bound hd hc hy) ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hz i a).trans (hr i)) (abs_nonneg _)

theorem pays_twice (hd : d.Valid (point o))
    (hc : ∀ j, |d.coeff o j| * D (d.left o j) (d.right o j) ≤ B)
    (hD : ∀ i j, 0 ≤ D i j) {p : I → ℝ} (hp : ∑ i, p i = 0)
    {a : I} (hr : ∀ i, D i a ≤ 4) (he : ∑ i, |p i - d.mean o i| ≤ B / 4) :
    W D p ≤ 2 * B := by
  linarith only [pays hd hc hD hp hr, he]

end
end SFM.PriceTransport.PairDraw
