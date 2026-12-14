module

public import SFM.SlabTilt
import Mathlib.Tactic.FieldSimp

/-!
# The normalized slack comparison

One family fixes a posterior and a law of activations. Every input has its
own measured scale, oracle, designated minimizer, and internal prices.
The two laws are applied in that order of dependence: first average signed
prices over activations for a given input, then divide by that input's scale
before taking the posterior expectation.

The result spells out the size requirements on the exposed charges, the
three observation tests, and the small coefficients used in absorption.
-/

@[expose] public section
namespace SFM.SlabSlack
open Finset Slab Posterior Competitor Transport
noncomputable section

variable {α ι σ β F J Ω : Type*}

namespace Law
variable (ν : Law Ω)

/-- Average the input-dependent ratio. -/
def nav (θ z : Ω → ℝ) := scaledMean ν.support ν.prob θ z

theorem nav_add (θ z y : Ω → ℝ) :
    ν.nav θ (fun o => z o + y o) = ν.nav θ z + ν.nav θ y :=
  scaledMean_add _ _ _ _ _

theorem nav_mul (θ : Ω → ℝ) (c : ℝ) (z : Ω → ℝ) :
    ν.nav θ (fun o => c * z o) = c * ν.nav θ z := by
  rw [nav, nav, scaledMean, scaledMean, mul_sum]
  exact sum_congr rfl fun o _ => by rw [mul_div_assoc, mul_left_comm]

theorem nav_self {θ : Ω → ℝ} (h : ∀ o ∈ ν.support, 0 < θ o) : ν.nav θ θ = 1 := by
  apply Eq.trans _ ν.mass
  exact sum_congr rfl fun o ho => by rw [div_self (h o ho).ne', mul_one]

theorem nav_mono {θ z y : Ω → ℝ} (h : ∀ o ∈ ν.support, 0 < θ o)
    (hz : ∀ o ∈ ν.support, z o ≤ y o) : ν.nav θ z ≤ ν.nav θ y :=
  sum_le_sum fun o ho => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hz o ho) (h o ho).le) (ν.nonneg o ho)

theorem nav_nonneg {θ z : Ω → ℝ} (h : ∀ o ∈ ν.support, 0 < θ o)
    (hz : ∀ o ∈ ν.support, 0 ≤ z o) : 0 ≤ ν.nav θ z :=
  sum_nonneg fun o ho => mul_nonneg (ν.nonneg o ho) (div_nonneg (hz o ho) (h o ho).le)

end Law

def tilt (k : ℝ) := 1 / k ^ 4

variable [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {s : Scale ι}

/-- An arbitrary fixed setting of the experiments, with the retained posterior
on inputs and the public activation law. The measured bounds and the lift
requirements are pointwise on their respective supports. -/
structure Family (D : Layout α ι σ) (r : α ↪ β) (s : Scale ι) (Ω J : Type*) where
  ν : Law Ω
  μ : Law J
  V : Ω → Visit D r
  π : Ω → J → List ι
  b : Ω → J → α → ℝ
  orders : ∀ o ∈ ν.support, ∀ j ∈ μ.support, (π o j).Perm D.order
  prices : ∀ o ∈ ν.support, ∀ j ∈ μ.support, IsLift D.A r (V o).f (b o j) ∅ (π o j)
  B : Ω → ℝ
  M : Ω → ℝ
  nonneg : ∀ o ∈ ν.support, 0 ≤ B o
  calibrated : ∀ o ∈ ν.support, W s.cost (balanced (V o).g) ≤ M o
  positive : ∀ o ∈ ν.support, 0 < (V o).theta s (B o) (M o)
  retained : ∀ o ∈ ν.support, (V o).Retained
  N : ℕ
  tail : ∀ o ∈ ν.support, (V o).low.card ≤ N
  R : ℝ
  R_nonneg : 0 ≤ R
  signed : ∀ o ∈ ν.support, SignedMean (μ.vector (b o) - (V o).b) (R * B o)

namespace Family
variable (H : Family D r s Ω J)

def p := means H.V H.ν.support H.ν.prob
def θ (o : Ω) := (H.V o).theta s (H.B o) (H.M o)
def budget (o : Ω) := H.B o + slabBudget s (H.V o)
def gap (o : Ω) := (H.V o).gap
def delta (o : Ω) := (H.V o).activationSlack H.μ.support H.μ.prob (H.b o)
def endpoint (o : Ω) := endpoints (H.V o)
def outer (o : Ω) := exterior D H.p (H.V o).X (H.μ.vector (H.b o))
def inner (o : Ω) :=
  H.μ.mean fun j => internal D (H.b o j) ((H.V o).centered H.p)
def kept (o : Ω) := (H.V o).keptPair ((H.V o).centered H.p)
def change (o : Ω) := internal D (H.μ.vector (H.b o) - (H.V o).b) ((H.V o).centered H.p)

theorem θ_pos : ∀ o ∈ H.ν.support, 0 < H.θ o := H.positive

theorem gap_nonneg : 0 ≤ H.ν.nav H.θ H.gap :=
  H.ν.nav_nonneg H.θ_pos (fun o _ => (H.V o).gap_nonneg)

theorem endpoint_nonneg : 0 ≤ H.ν.nav H.θ H.endpoint :=
  H.ν.nav_nonneg H.θ_pos (fun o _ => sum_nonneg fun z _ => (H.V o).endpoint_nonneg z)

/-- A tree for each treated atom controls its representative contrast under
the common retained law. -/
def EdgeControl (k τ : ℝ) : Prop :=
  ∃ E : ι → Finset (α × α), ∀ i, (∃ x ∈ D.A i, x ∈ D.treated) →
    Pressure.Spans (D.A i) (E i) ∧ ((E i).card : ℝ) ≤ k ∧
      ∀ e ∈ E i, H.ν.mean (fun o => Pressure.disagreement (H.V o).X e.1 e.2) ≤ 2 * τ

/-- Three signed experiments. Each bound is on a posterior integral,
not a pointwise estimate of a vector or of the minimizer. -/
structure Tests (k : ℝ) : Prop where
  exterior : |H.ν.nav H.θ H.outer| ≤ 1 / k ^ 3
  reference : |H.ν.nav H.θ H.kept| ≤ (1 / k ^ 3) / 2
  exchange : |H.ν.nav H.θ H.change| ≤ (1 / k ^ 3) / 2

theorem internal_bound {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (hs : H.EdgeControl k τ) (ht : H.Tests k) :
    |H.ν.nav H.θ H.inner| ≤ 1 / k ^ 3 + 8 * H.N * k * τ * H.ν.nav H.θ H.gap := by
  obtain ⟨E, he⟩ := hs
  have hp := contrast_from_edges H.V H.ν.support H.ν.prob H.ν.nonneg E hτ he
  have h := internal_estimate H.V H.ν.support H.ν.prob H.θ H.ν.nonneg H.θ_pos
    H.retained H.tail hk hτ hp H.μ.support H.μ.prob H.b ht.reference ht.exchange
  rw [add_halves] at h
  exact h

variable [Fintype F] [Nonempty F] (G : Geometry D s H.p F)

def transport (o : Ω) := H.μ.mean fun j => G.payment (H.b o j)

/-- The exposure controls two distinct quantities, the mean order loss
and the sum of widths of the supplied separating fields. -/
structure Exposure (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  orders : ∀ o ∈ H.ν.support,
    H.μ.mean (fun j => orderLoss (H.V o) (H.b o j)) ≤ L * H.B o
  fields : ∀ o ∈ H.ν.support, G.energy (H.V o) ≤ L * H.B o

/-- Explicit replacements for the four small-coefficient estimates. The first
uses the full augmented transport metric, the second uses only the tail and
edge parameters, and the others use the two internal geometric errors. -/
structure Margins (k τ : ℝ) : Prop where
  size : 5 ≤ k
  edge : 0 ≤ τ
  transport : tilt k * G.lip ≤ s.κ / 4
  discards : 64 * H.N * k * τ ≤ tilt k
  exceptional : 8 * H.N * G.internalRate (tilt k) ≤ tilt k
  measured : G.internalRate (tilt k) * slabFactor D s H.R ≤ 1 / k ^ 3

end Family

private theorem absorb {k τ N u t e c A g κ T Δ Γ O I Y : ℝ}
    (hA : 0 ≤ g * A) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hN : 0 ≤ N) (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (hd : 64 * N * k * τ ≤ t) (hx : 8 * N * e ≤ t) (hc : e * c ≤ u)
    (ho : |O| ≤ u) (hi : |I| ≤ u + 8 * N * k * τ * Γ)
    (h : Δ + g / 2 * A + κ / 4 * T + t * Γ ≤
      (1 + t) * (O + I) + e * (c + 2 * N * Γ) + Y) :
    Δ + (1 / 4) * (g * A) + κ / 4 * T + t / 2 * Γ ≤ Y + 5 * u := by
  have htests : O + I ≤ 2 * u + 8 * N * k * τ * Γ := by
    linarith only [(le_abs_self O).trans ho, (le_abs_self I).trans hi]
  have hm : 1 + t ≤ 2 := by linarith only [ht']
  have hn : 0 ≤ 8 * N * k * τ * Γ := by positivity
  have hdiscard : (1 + t) * (8 * N * k * τ * Γ) ≤ t / 4 * Γ := by
    linarith only [mul_le_mul_of_nonneg_right hm hn, mul_le_mul_of_nonneg_right hd hΓ]
  have hexception : e * (2 * N * Γ) ≤ t / 4 * Γ := by
    linarith only [mul_le_mul_of_nonneg_right hx hΓ]
  linarith only [h, hA, hc, hdiscard, hexception, mul_le_mul_of_nonneg_right hm hu,
    mul_le_mul_of_nonneg_left htests (add_nonneg zero_le_one ht)]

private theorem tilt_le_one {k : ℝ} (hk : 5 ≤ k) : tilt k ≤ 1 := by
  have hx : 1 ≤ k := by linarith
  exact div_le_self zero_le_one (one_le_pow₀ hx)

private theorem power_saving {k : ℝ} (hk : 5 ≤ k) : 5 * (1 / k ^ 3) ≤ 1 / k ^ 2 := by
  have hp : 0 < k := by linarith
  field_simp
  exact hk

namespace Family
variable (H : Family D r s Ω J) [Fintype F] [Nonempty F] [DecidableEq F]
  (G : Geometry D s H.p F)

/-- The reserve and the tilted identity already hold with the same scale at
each input, before any posterior averaging. Only the two signed pairings
remain unbounded at this stage. -/
theorem pointwise {t L : ℝ} (ht : 0 ≤ t) (htp : t * G.lip ≤ s.κ / 4)
    (he : H.Exposure G L) (o : Ω) (ho : o ∈ H.ν.support) :
    H.delta o + s.g₀ / 2 * H.endpoint o + s.κ / 4 * H.transport G o + t * H.gap o ≤
      (1 + t) * (H.outer o + H.inner o) +
        G.internalRate t * (slabFactor D s H.R * H.θ o + 2 * H.N * H.gap o) +
        G.tariff t L * H.budget o := by
  have h := G.activation (H.V o) H.μ (H.π o) (H.b o) (H.orders o ho) (H.prices o ho)
    ht htp he.nonneg (H.nonneg o ho) (he.orders o ho) (he.fields o ho)
  have hn := treated_bound (H.V o) s H.μ (H.b o) (H.nonneg o ho) (H.calibrated o ho)
    H.R_nonneg (H.positive o ho) (H.retained o ho) (H.tail o ho) (H.signed o ho)
  exact h.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hn (G.internalRate_nn ht))) le_rfl)

/-- Divide by each world's own measured scale. The constant in front of the
gap from exceptional slabs survives the normalization. -/
theorem posterior {t L : ℝ} (ht : 0 ≤ t) (htp : t * G.lip ≤ s.κ / 4)
    (he : H.Exposure G L) :
    H.ν.nav H.θ H.delta + s.g₀ / 2 * H.ν.nav H.θ H.endpoint +
      s.κ / 4 * H.ν.nav H.θ (H.transport G) + t * H.ν.nav H.θ H.gap ≤
      (1 + t) * (H.ν.nav H.θ H.outer + H.ν.nav H.θ H.inner) +
        G.internalRate t * (slabFactor D s H.R + 2 * H.N * H.ν.nav H.θ H.gap) +
        G.tariff t L * H.ν.nav H.θ H.budget := by
  have h := H.ν.nav_mono H.θ_pos (H.pointwise G ht htp he)
  simpa only [Law.nav_add, Law.nav_mul, H.ν.nav_self H.θ_pos, mul_one] using h

/-- Uniform slack estimate for one setting of the activation law. In the
paper's notation the four charges are slack, endpoint cost, transport, and
the gap at the reference center. The right side uses the explicit coefficient
`tariff` and the measured budget `B + B_sl`. -/
theorem uniform_slack {k τ L : ℝ} (he : H.Exposure G L) (hm : H.Margins G k τ)
    (hedge : H.EdgeControl k τ) (htests : H.Tests k) :
    H.ν.nav H.θ H.delta + (1 / 4) * H.ν.nav H.θ (fun o => s.g₀ * H.endpoint o) +
      s.κ / 4 * H.ν.nav H.θ (H.transport G) +
      1 / (2 * k ^ 4) * H.ν.nav H.θ H.gap ≤
      G.tariff (tilt k) L * H.ν.nav H.θ H.budget + 1 / k ^ 2 := by
  have hk : 0 < k := by linarith only [hm.size]
  have ht : 0 ≤ tilt k := by unfold tilt; positivity
  have hi := H.internal_bound hk.le hm.edge hedge htests
  have h := absorb (mul_nonneg s.g₀_pos.le H.endpoint_nonneg) H.gap_nonneg
    ht (tilt_le_one hm.size) (show (0 : ℝ) ≤ 1 / k ^ 3 by positivity) (Nat.cast_nonneg H.N)
    hk.le hm.edge hm.discards hm.exceptional hm.measured htests.exterior hi
    (H.posterior G ht hm.transport he)
  have heq : 1 / (2 * k ^ 4) = tilt k / 2 := by unfold tilt; ring
  rw [Law.nav_mul, heq]
  exact h.trans (add_le_add le_rfl (power_saving hm.size))

end Family

end
end SFM.SlabSlack
