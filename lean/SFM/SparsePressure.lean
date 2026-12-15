module
public import SFM.Budget
public import SFM.SlabSlack
public import SFM.PressureAssembly
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The one-sided coefficient at a sparse window

The support cap bounds the actual number of moving tiles. Dividing
the pressure inequality by the contact scale then cancels the
coefficient of the sparse metric. Every family pays one explicit
factor, including the error from the recorded precision.
-/

@[expose] public section
namespace SFM.Sparse

open Finset PermutationClock PressureAssembly SlabSlack
noncomputable section

/-- The contact loss C and the number G of groups enter linearly. -/
def weight (N : ℕ) (C G : ℝ) := 16 * C * (groupFactor N 1 * G + 1)

theorem weight_nn (N : ℕ) {C G : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) :
    0 ≤ weight N C G :=
  mul_nonneg (mul_nonneg (by norm_num) hC)
    (add_nonneg (mul_nonneg (groupFactor_nonneg N zero_le_one) hG) zero_le_one)

theorem moving_tiles (s : Budget.Scale) {r t : ℝ} (hr : 0 < r)
    (h : r^2 * t ≤ s.p (-16)) : t ≤ (s.p (-8) / r) ^ 2 := by
  rw [div_pow, le_div_iff₀ (by positivity : 0 < r^2), sq (s.p _), s.mul, mul_comm t]
  exact h

private theorem precision (s : Budget.Scale) {r Λ : ℝ} (hr : r ≤ 8)
    (hΛ : s.p (-640000000) ≤ Λ) :
    r * s.p (-6400000000) ≤ s.p (-8) * Λ := by
  have ht := s.step_le (show (-6400000000 : ℤ) < -640000008 by decide)
  apply le_trans _ (mul_le_mul_of_nonneg_left hΛ (s.nn (-8)))
  rw [s.mul]
  exact (mul_le_mul_of_nonneg_right (hr.trans (by norm_num)) (s.nn _)).trans ht

theorem coefficient (s : Budget.Scale) (N : ℕ)
    {R C σ r G m Λ : ℝ} (hm : 0 ≤ m) (hC : 0 ≤ C)
    (hr : 0 < r) (hr' : r ≤ 8) (hΛ : s.p (-640000000) ≤ Λ)
    (hcontact : R ≤ C * r * σ)
    (hpressure : m * σ ≤
      4 * (2 * groupFactor N (s.p (-8) / r) * (G * Λ) + 2 * s.p (-6400000000))) :
    2 * R * m ≤ weight N C G * s.p (-8) * Λ := by
  have hfact : groupFactor N (s.p (-8) / r) * r = groupFactor N 1 * s.p (-8) := by
    unfold groupFactor threshold
    field_simp
  have hp := precision s hr' hΛ
  calc
    _ ≤ 2 * (C * r * σ) * m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcontact zero_le_two) hm
    _ = 2 * C * r * (m * σ) := by ring
    _ ≤ 2 * C * r * (4 * (2 * groupFactor N (s.p (-8) / r) * (G * Λ) +
        2 * s.p (-6400000000))) := mul_le_mul_of_nonneg_left hpressure (by positivity)
    _ = 16 * C * (groupFactor N (s.p (-8) / r) * r * G * Λ + r * s.p (-6400000000)) :=
      by ring
    _ ≤ 16 * C * (groupFactor N 1 * s.p (-8) * G * Λ + s.p (-8) * Λ) := by
      rw [hfact]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) (by positivity)
    _ = _ := by unfold weight; ring

variable {Ω α ι κ γ β Y : Type*}
  [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
  [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype Y]
  {N : ℕ} {G Λ : ℝ}

/-- The normalization is inside the average over the actual retained
support. The recording channel is allowed to refine the cell identity. -/
theorem family_pressure (s : Budget.Scale) (ν : Law Ω) (θ B : Ω → ℝ)
    {F : Tables (↥ν.support) α ι κ} {L : Side α ι κ γ} {V : Side α ι κ β}
    (E : Probe F L V Y N G Λ) {R C σ r δ η : ℝ} {d : α → α → ℝ} {ω : Y → ℝ}
    (hprior : ∀ o, E.law.prior o = ν.prob o)
    (hB : ∀ o : ↥ν.support, B o / θ o = 2 * R * F.volume o)
    (hN : 0 < N) (hG : 0 ≤ G) (hσ : 0 < σ) (hC : 0 ≤ C)
    (hr : 0 < r) (hr' : r ≤ 8) (hΛ : s.p (-640000000) ≤ Λ)
    (hcontact : R ≤ C * r * σ)
    (hsize : ∀ i, r^2 * ((L.size i + 1 : ℕ) : ℝ) ≤ s.p (-16))
    (hosc : ∀ o u, |F.volume u - F.volume o| ≤ s.p (-6400000000))
    (h : E.Relative d ω) (hmean : E.law.mean ω ≤ 1 / 16)
    (rep : ι → α) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hcase : ∀ y ∈ E.law.live, E.OneCase rep d η y)
    (hsep : ∀ y ∈ E.law.live, σ ≤ d (rep (E.cellAt y).left) (rep (E.cellAt y).right))
    (hclose : ∀ y ∈ E.law.live, d (rep (E.cellAt y).left) (L.point (E.cellAt y).left) ≤ δ)
    (hsmall : 8 * (2 / (N : ℝ) ^ 89 + 2 * (4 * η + 2 * δ)) ≤ σ) :
    ν.nav θ B ≤ weight N C G * s.p (-8) * Λ := by
  have he : ν.nav θ B = 2 * R * E.meanMass := by
    rw [Law.nav, Slab.scaledMean, ← sum_coe_sort, Probe.meanMass, Channel.priorMean, mul_sum]
    refine sum_congr rfl fun o _ => ?_
    rw [hprior, hB, mul_left_comm]
  rw [he]
  have hres := E.one_sided hN hG (div_pos (s.positive (-8)) hr)
    (fun i => moving_tiles s hr (hsize i)) hosc h hmean rep hσ hδ hη hcase hsep hclose hsmall
  exact coefficient s N E.meanMass_nonneg hC hr hr' hΛ hcontact hres

/-- The activation factor and the window scale remain outside the
table-dependent normalization. -/
theorem normalize {W : Type*} [Fintype W] (R θ : ℝ) (p H : W → ℝ) :
    (2 * R * ∑ i, p i * H i) / θ = 2 * R * ∑ i, p i * H i / θ := by
  rw [← sum_div, mul_div_assoc]

/-- Sum over all sparse families. Zero-volume families can be discarded
before forming their individual normalized probes. -/
theorem total_pressure (s : Budget.Scale) (ν : Law Ω) (θ B J : Ω → ℝ)
    {I : Type*} (S : Finset I) (b : I → Ω → ℝ) (w : I → ℝ) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (hB : ∀ o ∈ ν.support, B o ≤ J o + ∑ i ∈ S, b i o)
    (hw : ∑ i ∈ S, w i ≤ s.p 1)
    (hb : ∀ i ∈ S, ν.nav θ (b i) ≤ w i * s.p (-8) * Λ) :
    ν.nav θ B ≤ ν.nav θ J + s.p (-7) * Λ := by
  apply le_trans (ν.nav_mono hθ hB)
  rw [Law.nav_add]
  refine add_le_add le_rfl ?_
  have he : ν.nav θ (fun o => ∑ i ∈ S, b i o) = ∑ i ∈ S, ν.nav θ (b i) := by
    simp only [Law.nav, Slab.scaledMean, sum_div, mul_sum]
    rw [sum_comm]
  rw [he]
  refine (sum_le_sum hb).trans ?_
  rw [← sum_mul, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ hΛ
  exact (mul_le_mul_of_nonneg_right hw (s.nn _)).trans_eq (s.mul 1 (-8))

end
end SFM.Sparse
