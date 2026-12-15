module

public import SFM.BaseFieldMode
import Mathlib.Tactic.Positivity

/-!
# Margins for the primary pressure tests

In a short retained window the atoms are unanimous. For a larger
window the linear arm with intercept forces the distance above the
entire tree charge. Both cases allow the same relative margin.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Budget PressureAssembly
noncomputable section

variable (b : Scale) {t h a L : ℝ} {N : ℕ}

/-- Four products of 32 suffice to absorb 4096. -/
theorem margin_step {i j : ℤ} (h : i + 3 ≤ j) : 4096 * b.p i ≤ b.p j := by
  linarith only [b.nn i, b.step_le (show i < i+1 by omega),
    b.step_le (show i+1 < i+2 by omega), b.step_le (show i+2 < j by omega)]

theorem pressure_floor (hN : b.n ≤ (N : ℝ)) (ht : b.p (-32000065) ≤ t) :
    2 / (N : ℝ) ^ 89 ≤ t / 4096 := by
  have hn := b.one_le.trans hN
  have hpow : b.p 64000000 ≤ (N : ℝ) ^ 89 := by
    rw [show b.p 64000000 = b.n ^ 2 by rw [sq, ← b.unit, b.mul]; rfl]
    exact (pow_le_pow_left₀ (zero_le_one.trans b.one_le) hN _).trans
      (pow_le_pow_right₀ hn (by decide))
  rw [div_le_iff₀ ((b.positive _).trans_le hpow)]
  have hh := mul_le_mul ht hpow (b.nn _) ((b.nn _).trans ht)
  rw [b.mul] at hh
  have hs := b.step_le (show (0:ℤ) < 1 by decide)
  rw [b.pzero] at hs
  have hu := margin_step b (show (1:ℤ) + 3 ≤ -32000065 + 64000000 by decide)
  linarith only [hh, hs, hu]

theorem primary_margins (hN : b.n ≤ (N : ℝ)) (ht : b.p (-32000065) ≤ t) :
    8 * (2 / (N : ℝ) ^ 89 + 2 * (4 * (t/4096) + 2 * (t/4096))) ≤ t ∧
    32 * (2 / (N : ℝ) ^ 89 + 2 * (8 * (t/4096) + 4 * (t/4096))) ≤ t := by
  constructor <;> linarith only [pressure_floor b hN ht, (b.nn _).trans ht]

theorem large_tree (ha : a ≤ b.p (-15872000)) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hL' : L ≤ b.p 1)
    (hh : b.p (-32000000) ≤ h) (hc : h ≤ L * b.p 64 * price b a t) :
    b.p (-31647999) ≤ t / 4096 := by
  have hm := margin_step b (show (-31647999:ℤ) + 3 ≤ -31200066 by decide)
  linarith only [hm, large_window b ha ht hL hL' hh hc]

variable {Ω α ι W γ : Type*} [DecidableEq α] [Fintype W]
  {F : Tables Ω α ι W} {A : Side α ι W γ} {rep : ι → α} {d : α → α → ℝ}

/-- Only atoms in the retained lists need an internal tree witness.
At heights below 1/n all of their labels have equal retained bits. -/
def RetainedTrees (F : Tables Ω α ι W) (A : Side α ι W γ) (rep : ι → α)
    (d : α → α → ℝ) (height : ℝ) : Prop :=
  ∀ k u, ∀ i ∈ A.atoms u k,
    (∀ x ∈ F.atom i, d (rep i) x = 0) ∨
    (b.p (-32000000) ≤ height ∧ Probe.TreeBound (F.atom i) (rep i) d (b.p (-31647999)))

theorem retained_trees (hrep : ∀ i, rep i ∈ F.atom i)
    (ha : a ≤ b.p (-15872000)) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hL' : L ≤ b.p 1) (hc : h ≤ L * b.p 64 * price b a t)
    (hr : RetainedTrees b F A rep d h) : TreeOn F A rep d (t / 4096) := by
  intro k u i hi
  rcases hr k u i hi with hz | ⟨hh, h₀, edges, hs, he⟩
  · exact unanimous_tree (hrep i) hz (by positivity)
  exact ⟨h₀, edges, hs, he.trans (large_tree b ha ht hL hL' hh hc)⟩

end
end SFM.BaseField
