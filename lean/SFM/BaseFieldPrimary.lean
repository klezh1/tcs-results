module

public import SFM.BaseFieldEnergy
import Mathlib.Tactic.Positivity

/-!
# Trial selection at an actual primary fold

The proof charges the threshold masks to the original ramp width, all
shifted meshes to the sum of the field widths, and the measured profile
to the threshold masks. Amplification is applied before any pilot outcomes.
-/

@[expose] public section
namespace SFM.BaseField

open Finset Folds SlabSlack Widths
noncomputable section

variable {α Z : Type*} [Fintype α] [DecidableEq α] [Fintype Z]
    {f : Finset α → ℝ} {q g : α → ℝ}
    {R S : Finset ℝ} {a b l t u J : ℝ} {m d : ℕ}

/-- The four contributions to V at fixed input and elementary draw. -/
def energyCost (f : Finset α → ℝ) (g q φ : α → ℝ) (z : Z → α → ℝ)
    (S : Finset ℝ) (l t u J h : ℝ) (phase : Z → ℝ → Fin m) (x : ℝ × Fin m) :=
  J + h * energy f g q φ x.1 + gridEnergy f g q z S l t u phase x.2 +
    h * profile f q φ x.1

theorem energy_nonneg (hf : IsSubmodular f) (hg : IsBase f g)
    (hJ : 0 ≤ J) (hu : 0 ≤ u) {h : ℝ} (hh : 0 ≤ h)
    (φ : α → ℝ) (z : Z → α → ℝ) (phase : Z → ℝ → Fin m) (x : ℝ × Fin m) :
    0 ≤ energyCost f g q φ z S l t u J h phase x :=
  add_nonneg (add_nonneg (add_nonneg hJ (mul_nonneg hh (energy_nonnegative hg _ _ _)))
    (grid_nonnegative hg z hu phase _)) (mul_nonneg hh (gap_nonneg hf _ _))

variable (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
  (hq : lovasz f q = ∑ i, q i * g i)
  (n : ℕ) (v φ : ℕ → α → ℝ)
  (hc : ∀ k ≤ n, Recenter (v k) (φ k)) (hn : ∀ k < n, v (k+1) = magnitude (φ k))
  (hgrid : Grid R q (φ n)) (ha : a ∈ R) (hb : b ∈ R) (hab : a < b)
  (hm : 0 < m) (hpos : 0 < sweep R a b (profile f q (φ n)))
  (z : Z → α → ℝ) (hgri : ∀ i, Grid S q (z i))
  (hu : ∀ y ∈ S, l < y → y ≤ t → levelGap S y = u / m)
  (phase : Z → ℝ → Fin m)
  (hJ : centeredWidth f q (v 0) ≤ J) (hZ : (∑ i, centeredWidth f q (z i)) ≤ J)

include hf he hg hq hc hn hgrid ha hb hab hm hpos hgri hu hJ hZ in
theorem comparison_energy :
    let P := primary hf q (φ n) ha hb hab hm hpos
    let V := energyCost f g q (φ n) z S l t u J (b-a) phase
    0 < J ∧ P.b ≤ J ∧ P.μ.mean V ≤ 4 * J := by
  obtain ⟨hw, hw'⟩ := fold_local hf he hg hq n v φ hc hn hgrid a b
  have ht := hw.trans (hw'.trans hJ)
  have hle := (sweep_profile_le hg q (φ n) R a b).trans ht
  refine ⟨hpos.trans_le hle, hle, ?_⟩
  change (joint (thresholdLaw ha hb hab) (shifts hm)).mean
    (energyCost f g q (φ n) z S l t u J (b - a) phase) ≤ _
  unfold energyCost
  rw [Law.mean_add, Law.mean_add, Law.mean_add, Law.mean_const,
    joint_left _ _ (fun x => (b - a) * energy f g q (φ n) x),
    joint_right _ _ (gridEnergy f g q z S l t u phase),
    joint_left _ _ (fun x => (b - a) * profile f q (φ n) x),
    threshold_mean, threshold_mean]
  linarith only [hle, ht, (grid_mean he hg hq hm z hgri hu phase).trans hZ]

include hf he hg hq hc hn hgrid ha hb hab hm hpos hgri hu hJ hZ in
/-- All but a geometric tail of trial lists yield a selected trial
whenever the pilots satisfy the local score bounds on that list. The
output inequality also includes the measured activation mass. -/
theorem primary_trials (hu0 : 0 ≤ u)
    (hpiece : ∀ y ∈ R, a < y → y ≤ b → 2 * (b - a) ≤ 2 ^ d * levelGap R y)
    (r : ℕ) :
    let P := primary hf q (φ n) ha hb hab hm hpos
    let V := energyCost f g q (φ n) z S l t u J (b-a) phase
    let μ := trials P.draw r
    μ.mean (P.failed d V (4 * J)) ≤ (3 / 4 : ℝ) ^ r ∧
    ∀ x ∈ μ.support, P.failed d V (4 * J) x = 0 →
      ∀ (score : Fin r → ℝ) (C : ℝ), 0 ≤ C →
        (∀ i, P.accept (x i) → score i ≤ C * (P.p d (x i) * V (x i))) →
        ∃ i, select (fun i => P.accept (x i)) score = some i ∧ P.accept (x i) ∧
          score i ≤ 8 * C * J ∧ P.b / 2 ≤ 2 * P.h * P.p d (x i) * P.H (x i) ∧
          2 * P.h * P.p d (x i) * P.H (x i) ≤ P.b := by
  let P := primary hf q (φ n) ha hb hab hm hpos
  let V := energyCost f g q (φ n) z S l t u J (b - a) phase
  have hd := primary_covers hf q (φ n) ha hb hab hm hpos hpiece
  obtain ⟨hj, _, havg⟩ :=
    comparison_energy hf he hg hq n v φ hc hn hgrid ha hb hab hm hpos z hgri hu phase hJ hZ
  have hv : ∀ x ∈ P.μ.support, 0 ≤ V x :=
    fun x _ => energy_nonneg hf hg hj.le hu0 (sub_nonneg.mpr hab.le) (φ n) z phase x
  refine ⟨P.amplified hd (by positivity) hv havg r, ?_⟩
  intro x hx hx' score C hC hc'
  have hgood : ∃ i, P.good d V (4 * J) (x i) := by
    by_contra hn'
    change P.failed d V (4 * J) x = 0 at hx'
    simp only [Profile.failed, ite_eq_right hn', one_ne_zero] at hx'
  obtain ⟨i, hi, ha', hscore, hr⟩ := P.selected_trial hx hd hgood score hC hc'
  exact ⟨i, hi, ha', hscore.trans_eq (by ring), hr⟩

end
end SFM.BaseField
