module

public import SFM.BaseFieldExposure
public import SFM.PressureAssembly

/-!
# Primary pressure from the finite permutation probes

The input law is the current retained posterior. The probe ranges on
its support, so the identification of its normalized masses never
requires information about a zero-weight world outside the fiber.
A zero family is dealt with separately. The hypotheses for a positive
family distinguish the one-sided group bound from the two-sided
matching bound. The same scale and slack budget are used in both.
-/

@[expose] public section
namespace SFM.BaseField

open Finset SlabSlack PressureAssembly PermutationClock Centering Posterior
noncomputable section

/-- The logarithmic factor in the harmonic estimate is independent of
the geometric square-root factor of the experiment. -/
theorem groupFactor_linear (N : ℕ) (K : ℝ) :
    groupFactor N K = groupFactor N 1 * K := by
  unfold groupFactor threshold
  ring

theorem one_le_groupFactor (N : ℕ) : 1 ≤ groupFactor N 1 := by
  unfold groupFactor threshold
  have hk : 1 ≤ (4 * (orderFor N : ℝ) + 1) * 1 := by
    rw [mul_one]
    exact le_add_of_nonneg_left (by positivity)
  have hd : 1 ≤ 2 + 4 * ((Nat.clog 2 N : ℝ) + 1) := by
    exact one_le_two.trans (le_add_of_nonneg_right (by positivity))
  exact one_le_mul_of_one_le_of_one_le hk hd

/-! ## Numerical saving common to both experiments -/

/-- The enlarged scale (G) counts groups. The two geometric
alternatives both give (hK/s ≤ L ρ^{-6}). The stated bound retains
the two powers of ρ spent on the groups. -/
theorem primary_arithmetic (b : Budget.Scale) {N : ℕ} {G Λ K h s ε m U L : ℝ}
    (hG : 1 ≤ G) (hΛ : 0 ≤ Λ) (hK : 1 ≤ K)
    (hh : 0 ≤ h) (hs : 0 < s) (hε : ε ≤ Λ)
    (hg : G ≤ U * b.p 64)
    (hscale : h * K ≤ L * b.p (-192) * s)
    (hpressure : m * s ≤ 32 * (2 * groupFactor N K * (G * Λ) + 2 * ε)) :
    2 * h * m ≤ (256 * groupFactor N 1 * U * L) * b.p (-128) * Λ := by
  have hu : 0 ≤ U := nonneg_of_mul_nonneg_left ((zero_le_one.trans hG).trans hg)
    (b.positive _)
  have hsmall : ε ≤ groupFactor N K * (G * Λ) := by
    refine hε.trans ?_
    rw [groupFactor_linear]
    exact le_mul_of_one_le_left hΛ hG |>.trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hG) hΛ)
        (one_le_mul_of_one_le_of_one_le (one_le_groupFactor N) hK))
  have htest : m * s ≤ 128 * groupFactor N K * (G * Λ) := by
    linarith only [hpressure, hsmall]
  have hη := groupFactor_nonneg N (zero_le_one.trans hK)
  have hn := groupFactor_nonneg N zero_le_one
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = (2 * h) * (m * s) := by ring
    _ ≤ (2 * h) * (128 * groupFactor N K * (G * Λ)) :=
      mul_le_mul_of_nonneg_left htest (by positivity)
    _ ≤ (2 * h) * (128 * groupFactor N K * ((U * b.p 64) * Λ)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hΛ) (by positivity))
        (by positivity)
    _ = (256 * groupFactor N 1 * U * b.p 64 * Λ) * (h * K) := by
      rw [groupFactor_linear]
      ring
    _ ≤ (256 * groupFactor N 1 * U * b.p 64 * Λ) * (L * b.p (-192) * s) :=
      mul_le_mul_of_nonneg_left hscale (by have := b.nn 64; positivity)
    _ = _ := by
      rw [show b.p (-128) = b.p 64 * b.p (-192) by rw [b.mul]; rfl]
      ring

variable {Ω Y α ι W γ β : Type*}
    [Fintype Y] [DecidableEq α] [Fintype W] [DecidableEq W]
    [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β] [DecidableEq ι]
    {ν : Law Ω} {F : Tables (↥ν.support) α ι W}
    {A : Side α ι W γ} {B : Side α ι W β}
    {N : ℕ} {G Λ K : ℝ}

omit [DecidableEq W] in
/-- Match the recorded probe's weighted entries to the activated rectangle
masses before applying either form of the permutation test. -/
theorem nav_exposed (E : Probe F A B Y N G Λ)
    (h : ℝ) (p : W → ℝ) (M : W → Ω → ℝ) (θ : Ω → ℝ)
    (hprior : ∀ o, E.law.prior o = ν.prob o)
    (hmass : ∀ i o, F.H i o = p i * M i o / θ o) :
    ν.nav θ (exposed h p M) = 2 * h * E.meanMass := by
  rw [Law.nav, Slab.scaledMean, ← sum_coe_sort, Probe.meanMass, Channel.priorMean, mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [hprior, Tables.volume, exposed, mul_div_assoc, mul_left_comm (ν.prob _)]
  congr 2
  simp only [hmass, div_eq_mul_inv, sum_mul]

variable [Fintype α] {d : α → α → ℝ} {ω : Y → ℝ} {η δ s ε : ℝ}

/-- Local hypotheses for the permutation test on a positive-volume family.
The choice of `K` is used in the geometric estimate and the experiment. -/
inductive Mode (E : Probe F A B Y N G Λ) (rep : ι → α) (d : α → α → ℝ)
    (K s δ η : ℝ) : Prop
  | single
      (size : ∀ i, ((A.size i + 1 : ℕ) : ℝ) ≤ K ^ 2)
      (atoms : ∀ y ∈ E.law.live, E.OneCase rep d η y)
      (separate : ∀ y ∈ E.law.live, s ≤ d (rep (E.cellAt y).left) (rep (E.cellAt y).right))
      (close : ∀ y ∈ E.law.live, d (rep (E.cellAt y).left) (A.point (E.cellAt y).left) ≤ δ)
      (small : 8 * (2 / (N : ℝ) ^ 89 + 2 * (4 * η + 2 * δ)) ≤ s)
  | both (V : Finset α) (n : ℕ) (r : ℝ)
      (anchors : E.Anchors V rep d η δ)
      (cover : ∀ y ∈ E.law.live, s ≤ E.distance d y ∧ E.distance d y < s * 2 ^ n)
      (radius : 4 * ((Nat.clog 2 V.card : ℝ) + 1) ≤ r)
      (matching : ∀ j ∈ range n, ∀ o k, HasMatching
        (fun x z => d x z ≤ 4 * (s * 2 ^ j * r) ∧ bit (F.X o) x ≠ bit (F.X o) z) V k →
          (k : ℝ) ≤ K ^ 2 * 2 ^ j / 4)
      (small : 32 * (2 / (N : ℝ) ^ 89 + 2 * (8 * η + 4 * δ)) ≤ s)

/-- The activated exposure of a primary family after using the exact
posterior volume, allowed precision error and corresponding test type. -/
theorem primary_pressure (b : Budget.Scale) (E : Probe F A B Y N G Λ)
    (h : ℝ) (p : W → ℝ) (M : W → Ω → ℝ) (θ : Ω → ℝ)
    (hprior : ∀ o, E.law.prior o = ν.prob o)
    (hmass : ∀ i o, F.H i o = p i * M i o / θ o)
    (hN : 0 < N) (hG : 1 ≤ G) (hΛ : 0 ≤ Λ) (hK : 1 ≤ K)
    (hh : 0 ≤ h) (hs : 0 < s) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hε : 0 ≤ ε) (hprec : ε ≤ Λ) (hosc : ∀ o u, |F.volume u - F.volume o| ≤ ε)
    (hrel : E.Relative d ω) (hmean : E.law.mean ω ≤ 1 / 16)
    (rep : ι → α) (hm : Mode E rep d K s δ η)
    {U L : ℝ} (hg : G ≤ U * b.p 64) (hscale : h * K ≤ L * b.p (-192) * s) :
    ν.nav θ (exposed h p M) ≤ (256 * groupFactor N 1 * U * L) * b.p (-128) * Λ := by
  rw [nav_exposed E h p M θ hprior hmass]
  apply primary_arithmetic b hG hΛ hK hh hs hprec hg hscale
  have hk := zero_lt_one.trans_le hK
  have hg' := zero_le_one.trans hG
  cases hm with
  | single hsize hatoms hsep hclose hsmall =>
    have hu := E.one_sided hN hg' hk hsize hosc hrel hmean rep hs hδ hη
      hatoms hsep hclose hsmall
    exact hu.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (by have := groupFactor_nonneg N hk.le; positivity))
  | both V n r ha hcov hr hmatch hsmall =>
    exact E.two_sided hN hg' hΛ hk hε hosc hrel (hmean.trans (by norm_num)) ha hs hδ hη
      hcov hr hmatch hsmall

end
end SFM.BaseField
