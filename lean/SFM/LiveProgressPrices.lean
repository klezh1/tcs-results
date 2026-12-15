module

public import SFM.LiveProgressFrame

/-!
# One upper estimate for each setting

For a fixed setting use the three recorded signals to bound its normalized
slack. At the reference setting also keep the reserve. Compare the two
transport metrics by the dual description, on the same input and before
normalizing the price cap.
-/

@[expose] public section
namespace SFM.LiveProgress

open Finset Slab SlabSlack Competitor Transport
noncomputable section

theorem inv_square (s : Budget.Scale) : 1 / s.p 32000 ^ 2 = s.p (-64000) := by
  rw [sq, s.mul, div_eq_iff (s.positive _).ne', s.mul]
  exact s.pzero.symm

theorem four_square (s : Budget.Scale) : 4 * (1 / s.p 32000 ^ 2) ≤ s.p (-63999) := by
  rw [inv_square]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 32) (s.nn _)).trans
    (s.step_le (by decide))

variable {α ι σ β Ω J F : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame
variable (A : Frame D r t Ω) (s : Budget.Scale)

def upper :=
  s.p 1 * (A.ν.nav A.θ A.B + A.ν.nav A.θ A.slab) + s.p (-63999)

theorem combined_nn (h : A.Positive) : 0 ≤ A.ν.nav A.θ A.B + A.ν.nav A.θ A.slab :=
  add_nonneg (A.ν.nav_nonneg h A.nonneg) (A.ν.nav_nonneg h fun o _ => A.slab_nn o)

theorem floor_le_upper (h : A.Positive) : s.p (-640000000) ≤ A.upper s :=
  (s.mono (show (-640000000 : ℤ) ≤ -63999 by decide)).trans
    (le_add_of_nonneg_left (mul_nonneg (s.nn _) (A.combined_nn h)))

/-- Calibration is pointwise. The coefficients bound the ratio between
the observed and true transport costs, and the exposure of auxiliary
fields relative to the measured exchange cost. -/
structure Calibration : Prop where
  upper : ∃ (a b : ℝ) (Jplus : Ω → ℝ), 0 ≤ a ∧
    a ≤ s.p 65 ∧ t.κ * a * b ≤ s.p 65 ∧
      (∀ o ∈ A.ν.support, Jplus o ≤ b * A.B o) ∧
      (∀ o ∈ A.ν.support, A.M o ≤ a * (A.T o + Jplus o))

theorem cap_le (h : A.Positive) (hc : A.Calibration s) :
    t.κ * A.ν.nav A.θ A.M ≤
      s.p 65 * (t.κ * A.ν.nav A.θ A.T + A.ν.nav A.θ A.B) := by
  obtain ⟨a, b, Jplus, ha, hu, hv, hJ, hM⟩ := hc.upper
  have hp (o : Ω) (ho : o ∈ A.ν.support) :
      t.κ * A.M o ≤ s.p 65 * (t.κ * A.T o + A.B o) := by
    have hx := (hM o ho).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hJ o ho)) ha)
    linarith only [mul_le_mul_of_nonneg_left hx t.κ_pos.le,
      mul_le_mul_of_nonneg_right hu (mul_nonneg t.κ_pos.le (A.T_nn o)),
      mul_le_mul_of_nonneg_right hv (A.nonneg o ho)]
  simpa only [SlabSlack.Law.nav_mul, SlabSlack.Law.nav_add] using A.ν.nav_mono h hp

variable [Fintype F] [Nonempty F] [DecidableEq F]

namespace Setting
variable {A} (S : A.Setting J) (h : A.Positive) (G : Geometry D t A.p F)

/-- The signals here are the three actual finite readings, including
their biases, posterior movement and transcript precision estimates. -/
structure Readings where
  L : ℝ
  τ : ℝ
  exposure : (S.family h).Exposure G L
  margins : (S.family h).Margins G (s.p 32000) τ
  edge : (S.family h).EdgeControl (s.p 32000) τ
  signals : (S.family h).Signals (s.p 32000)
  tariff : 4 * G.tariff (tilt (s.p 32000)) L ≤ s.p 1

def paid (G : Geometry D t A.p F) (o : Ω) := S.μ.mean (fun j => G.payment (S.b o j))

omit [DecidableEq F] in
theorem paid_nn (o : Ω) : 0 ≤ S.paid G o :=
  sum_nonneg fun _ hj => mul_nonneg (S.μ.nonneg _ hj) (G.payment_nonneg _)

theorem price_bound (Z : S.Readings s h G) :
    4 * S.expected + A.ν.nav A.θ A.endpoint + t.κ * A.ν.nav A.θ (S.paid G) ≤
      A.upper s := by
  have hc := (S.family h).uniform_of_signals G Z.exposure Z.margins Z.edge Z.signals
  change S.expected + (1 / 4) * A.ν.nav A.θ A.endpoint +
    t.κ / 4 * A.ν.nav A.θ (S.paid G) +
    1 / (2 * s.p 32000 ^ 4) * A.ν.nav A.θ (S.family h).gap ≤
    G.tariff (tilt (s.p 32000)) Z.L * A.ν.nav A.θ (fun o => A.B o + A.slab o) +
      1 / s.p 32000 ^ 2 at hc
  rw [SlabSlack.Law.nav_add] at hc
  have hg : 0 ≤ 1 / (2 * s.p 32000 ^ 4) * A.ν.nav A.θ (S.family h).gap :=
    mul_nonneg (by positivity) ((S.family h).gap_nonneg)
  unfold upper
  linarith only [hc, hg, four_square s,
    mul_le_mul_of_nonneg_right Z.tariff (A.combined_nn h)]

theorem expected_le (Z : S.Readings s h G) : S.expected ≤ A.upper s := by
  have he := A.ν.nav_nonneg h (fun o _ => A.endpoint_nn o)
  have ht := mul_nonneg t.κ_pos.le (A.ν.nav_nonneg h (fun o _ => S.paid_nn G o))
  linarith only [S.price_bound s h G Z, S.expected_nn h, he, ht]

end Setting

variable (h : A.Positive) (G : Geometry D t A.p F)

omit [DecidableEq F] in
theorem reference_payment (o : Ω) :
    A.reference.paid G o = W G.cost (balanced (A.V o).g) := by
  change A.reference.μ.mean (fun _ => W G.cost (balanced (A.V o).g)) = _
  exact A.reference.μ.mean_const _

omit [DecidableEq F] in
theorem T_le_payment (hcost : ∀ i j, t.cost i j ≤ G.cost i j) (o : Ω) :
    A.T o ≤ A.reference.paid G o := by
  rw [A.reference_payment]
  obtain ⟨z, hz, he⟩ := (W_isGreatest t.nonneg (balanced_total (A.V o).g)).1
  rw [T, he]
  exact dot_le_W G.reserve.nonneg (balanced_total _) (fun i j => (hz i j).trans (hcost i j))

theorem reserve_le (hcost : ∀ i j, t.cost i j ≤ G.cost i j) (Z : A.reference.Readings s h G) :
    A.ν.nav A.θ A.endpoint + t.κ * A.ν.nav A.θ A.T ≤ A.upper s := by
  have hp := A.ν.nav_mono h (fun o _ => A.T_le_payment G hcost o)
  linarith only [A.reference.price_bound s h G Z, A.reference.expected_nn h,
    mul_le_mul_of_nonneg_left hp t.κ_pos.le]

end Frame
end
end SFM.LiveProgress
