module
public import SFM.SparseBatch
public import SFM.BaseFieldFold

/-!
# The primary comparison with the physical grid masks

One phase controls every signed mesh of the restricted field family.
The trial value charges exactly those slots. The two threshold charges
use the same threshold, with expectation bounded by the width of the
original ramp before any folds.
-/

@[expose] public section
namespace SFM.FilterPilot
open Finset BaseField Widths Folds SlabSlack
noncomputable section

variable {α Z : Type} [Fintype α] [DecidableEq α] [Fintype Z]
    {f : Finset α → ℝ} {q g : α → ℝ}
    {R : Finset ℝ} {a δ u h J l t : ℝ} {m N : ℕ}
    {z : Z → α → ℝ}

def value (f : Finset α → ℝ) (g q φ : α → ℝ) (z : Z → α → ℝ)
    (N : ℕ) (a δ u h J : ℝ) (x : ℝ × Fin m) :=
  J + h * energy f g q φ x.1 +
    u * CountSort.energy (Slots.masks N (Slots.first a δ x.2) u q z) f g +
    h * profile f q φ x.1

variable (B : Sparse.Batch m N a δ u q z)
include B

theorem nonneg (hf : IsSubmodular f) (hg : IsBase f g)
    (hh : 0 ≤ h) (hJ : 0 ≤ J) (φ : α → ℝ) (x : ℝ × Fin m) :
    0 ≤ value f g q φ z N a δ u h J x :=
  add_nonneg (add_nonneg (add_nonneg hJ (mul_nonneg hh (energy_nonnegative hg _ _ _)))
    (B.nonneg hg x.2)) (mul_nonneg hh (gap_nonneg hf _ _))

theorem mean (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i)
    (v φ : ℕ → α → ℝ) (k : ℕ) (hc : ∀ i ≤ k, Recenter (v i) (φ i))
    (hn : ∀ i < k, v (i+1) = magnitude (φ i))
    (hgrid : Grid R q (φ k)) (hl : l ∈ R) (ht : t ∈ R) (hlt : l < t)
    (hJ : centeredWidth f q (v 0) ≤ J) (hZ : (∑ i, centeredWidth f q (z i)) ≤ J) :
    sweep R l t (profile f q (φ k)) ≤ J ∧
      (joint (thresholdLaw hl ht hlt) (shifts B.phases)).mean
        (value f g q (φ k) z N a δ u (t - l) J) ≤ 4 * J := by
  obtain ⟨hw, hw'⟩ := fold_local hf he hg hq k v φ hc hn hgrid l t
  have hb := hw.trans (hw'.trans hJ)
  have hp := (sweep_profile_le hg q (φ k) R l t).trans hb
  refine ⟨hp,?_⟩
  unfold value
  rw [Law.mean_add,Law.mean_add,Law.mean_add,Law.mean_const,
    joint_left _ _ (fun y => (t - l) * energy f g q (φ k) y),
    joint_right _ _ (fun j => u * CountSort.energy (Slots.masks N (Slots.first a δ j) u q z) f g),
    joint_left _ _ (fun y => (t - l) * profile f q (φ k) y),
    threshold_mean,threshold_mean]
  linarith only [hp,hb,(B.mean he hg hq).trans hZ]

variable {ε ζ : ℝ} {n k : ℕ} {v : α → ℝ}

theorem ramp (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i)
    (hε : 0 ≤ ε) (hε' : ε < 1) (hζ : 0 < ζ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ span ζ n) (hk : k ≤ n)
    (hgrid : Grid R q (angle ε ζ n v k)) (hl : l ∈ R) (ht : t ∈ R) (hlt : l < t)
    (i : Z) (hi : z i = fun j => roundRamp ε ζ n (v j)) :
    let J := ∑ j, centeredWidth f q (z j)
    sweep R l t (profile f q (angle ε ζ n v k)) ≤ J ∧
      (joint (thresholdLaw hl ht hlt) (shifts B.phases)).mean
        (value f g q (angle ε ζ n v k) z N a δ u (t - l) J) ≤ 4 * J := by
  have hi' : field ε ζ n v 0 = z i :=
    (funext fun j => folded_start ε ζ n (v j)).trans hi.symm
  refine mean B hf he hg hq (field ε ζ n v) (angle ε ζ n v) k
    (fun j _ => angle_center _ _ _ _ j)
    (fun _ hj => angle_next hε hε' hζ hv (hj.le.trans hk))
    hgrid hl ht hlt ?_ le_rfl
  rw [hi']
  exact single_le_sum (f := fun j => centeredWidth f q (z j))
    (fun _ _ => Lovasz.width_nonneg hf he _ _) (mem_univ i)

end
end SFM.FilterPilot
