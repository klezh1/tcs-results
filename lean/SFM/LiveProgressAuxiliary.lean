module

public import SFM.LiveProgressEmbedding

/-!
# Charging the extra list of transport coordinates

There is no need for a width measurement of an auxiliary coordinate.
Enlarge it by n^0.41, apply the finite centered-width comparison for
the full payment metric, and scale the result back by convexity.
The loss for a whole list of auxiliary coordinates is at most n^-0.4.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack Competitor Widths Lovasz
noncomputable section

variable {ι F H : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype F] [Nonempty F] [DecidableEq F] [Fintype H]

namespace Auxiliary
variable (s : Budget.Scale) {f : Finset ι → ℝ} (hf : IsSubmodular f) (he : f ∅ = 0)
  (q : ι → ℝ)

include hf he in
theorem scale (u : ι → ℝ) :
    centeredWidth f q u ≤
      s.p (-13120000) * centeredWidth f q (s.p 13120000 • u) := by
  have hu := (s.mono (show (-13120000 : ℤ) ≤ 0 by decide)).trans_eq s.pzero
  have hc := width_convex hf he q (s.p 13120000 • u) 0 (s.nn _) (sub_nonneg.mpr hu)
    (add_sub_cancel _ _)
  rw [smul_smul, s.mul, show s.p (-13120000 + 13120000) = 1 from s.pzero,
    one_smul, smul_zero, add_zero, width_zero, mul_zero, add_zero] at hc
  exact hc

variable {d : ι → ι → ℝ} {C : ℝ} {w : F → ι → ℝ}
  (hc : 1 ≤ C) (hd : ∀ i j, 0 ≤ d i j)
  (hw : ∀ i j, d i j ≤ C * univ.sup' univ_nonempty (fun k => |w k i - w k j|))
  (hr : s.p (-1) ≤ (128 * C * (Fintype.card F : ℝ) ^ 3)⁻¹)

include hf he hc hd hw hr in
theorem coordinate (z : ι → ℝ)
    (hz : ∀ i j, |z i - z j| ≤ s.p (-13760000) * d i j) :
    centeredWidth f q z ≤ s.p (-13120000) * ∑ k, centeredWidth f q (w k) := by
  refine (scale s hf he q z).trans (mul_le_mul_of_nonneg_left ?_ (s.nn _))
  have hl (i j : ι) :
      |(s.p 13120000 • z) i - (s.p 13120000 • z) j| ≤
        (128 * C * (Fintype.card F : ℝ) ^ 3)⁻¹ * d i j := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (s.positive _)]
    apply le_trans (mul_le_mul_of_nonneg_left (hz i j) (s.nn 13120000))
    rw [← mul_assoc, s.mul]
    exact mul_le_mul_of_nonneg_right ((s.mono (by decide)).trans hr) (hd i j)
  refine (Discrete.comparison hf he q _ w d hc hw hl).trans ?_
  exact div_le_self (sum_nonneg fun _ _ => width_nonneg hf he _ _)
    (Nat.one_le_cast.mpr Fintype.card_pos)

include hf he hc hd hw hr in
theorem energy (z : H → ι → ℝ) (hn : (Fintype.card H : ℝ) ≤ s.p 1)
    (hz : ∀ k i j, |z k i - z k j| ≤ s.p (-13760000) * d i j) :
    (∑ k, centeredWidth f q (z k)) ≤
      s.p (-12800000) * ∑ k, centeredWidth f q (w k) := by
  apply le_trans (sum_le_sum fun k _ => coordinate s hf he q hc hd hw hr (z k) (hz k))
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => width_nonneg hf he _ _)
  apply le_trans (mul_le_mul_of_nonneg_right hn (s.nn (-13120000)))
  rw [s.mul]
  exact s.mono (by decide)

variable {α σ β : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {p : α → ℝ}

theorem at_visit (G : Geometry D t p F) (hη : s.p (-1) ≤ G.η)
    (V : Visit D r) (z : H → ι → ℝ) (hn : (Fintype.card H : ℝ) ≤ s.p 1)
    (hz : ∀ k i j, |z k i - z k j| ≤ s.p (-13760000) * G.metric i j) :
    (∑ k, centeredWidth (table D.A V.f) D.q (z k)) ≤ s.p (-12800000) * G.energy V := by
  have hp := partition_of_perm D (.refl _)
  exact energy s (table_submodular D.A V.submodular hp.separate)
    (by simp [table, V.normalized]) D.q G.distortion_ge G.pseudo.nonneg G.separates
    (hη.trans ((Radix.slope_le G.slope G.radix).trans G.radius_le)) z hn hz

end Auxiliary
end
end SFM.LiveProgress
