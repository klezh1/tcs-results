module

public import SFM.SlabLocalLaw
public import SFM.Budget

/-!
# Charging within-slab width at a live history

The experiment is only needed when the total width is positive. All
pair probabilities and the input/slab marginal belong to the same
ordinary experiment law. The denominator θ is frozen before the draw.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab SlabSlack Movement RelativeGain
open scoped Classical
noncomputable section

variable {α ι σ β Ω : Type*} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}
  {s : Budget.Scale} {t : Slab.Scale ι} {ν : SlabSlack.Law Ω} {θ : Ω → ℝ}
  {V : Ω → Visit D r} {Q : ℕ} {gain Λ : ℝ}

theorem quiet_budget (s : Budget.Scale) (hs : 1024 ≤ s.p 1) (hq : (Q : ℝ) ≤ s.p 192000)
    (hquiet : gain ≤ s.p 64 / s.n * (Q : ℝ)) :
    s.p 704000 * gain ≤ 1 / 1024 := by
  have hn : 0 < s.n := zero_lt_one.trans_le s.one_le
  have he : s.p 64 / s.n = s.p (-31999936) := by
    rw [div_eq_iff hn.ne', ← s.unit, s.mul]
    norm_num
  rw [he] at hquiet
  have hh := hquiet.trans (mul_le_mul_of_nonneg_left hq (s.nn _))
  have h := mul_le_mul_of_nonneg_left hh (s.nn 704000)
  rw [s.mul, s.mul] at h
  refine h.trans ?_
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
  refine (mul_le_mul_of_nonneg_left hs (s.nn _)).trans ?_
  rw [s.mul, ← s.pzero]
  exact s.mono (by decide)

section
variable {A T L I : Type*} [Fintype A] [Fintype L] [Fintype I]
  {Z : L → Type*} [∀ l, Fintype (Z l)]

/-- Cross-atom geometry, frozen records and the full ordinary potential
for one test. The label set I of the Huber potential can include fixed bits. -/
structure Evidence (s : Budget.Scale) (P : Probe ν V A T)
    (R : Records A L Z) (X : I → A → Bool) (gain : ℝ) : Prop where
  read : ∀ u, LocalCover P.μ R P.G (P.left u) (P.right u) (s.p 704000)
  distance : ∀ u, s.p (-31680000) / 2 * prob P.μ.p P.G ≤
    gap P.G (P.left u) (P.right u) P.μ.p
  balance : ∀ u, gap P.G (P.left u) (P.right u) P.μ.p / 4 ≤
    prob P.μ.p (oriented P.G (P.left u) (P.right u) true)
  drop : gain = energy X R (s.p (-960000)) s.n P.μ.p -
    avg P.μ (fun a => energy X R (s.p (-960000)) s.n (Resample.kernel P.μ P.τ a))

theorem Evidence.probability {P : Probe ν V A T} {R : Records A L Z} {X : I → A → Bool}
    (h : Evidence s P R X gain) (hs : 1024 ≤ s.p 1) (hq : (Q : ℝ) ≤ s.p 192000)
    (hquiet : gain ≤ s.p 64 / s.n * (Q : ℝ)) :
    s.p (-31680000) / 2 / 8 ≤ retained P.μ P.G (flag P.success) := by
  have hn : 0 < s.n := zero_lt_one.trans_le s.one_le
  have hp : avg P.μ (spent P.μ P.τ R) ≤ gain := by
    rw [h.drop, ← mean_charge]
    exact avg_mono _ fun a _ => spent_le_charge _ _ _ _ (s.positive _) hn a
  exact selected_bound P.μ P.τ R P.G P.left P.right (s.nn 704000)
    (div_nonneg (s.nn _) two_pos.le) P.positive
    ((mul_le_mul_of_nonneg_left hp (s.nn _)).trans (quiet_budget s hs hq hquiet))
    h.read h.distance h.balance

end

/-- The allowance is at most k⁶, leaving a factor k for lower-order
overheads in the quartic base and cubic constrained minimization plans. -/
structure Test (s : Budget.Scale) (t : Slab.Scale ι) (ν : SlabSlack.Law Ω)
    (θ : Ω → ℝ) (V : Ω → Visit D r) (Q : ℕ) (gain : ℝ) : Prop where
  large : 1024 ≤ s.p 1
  width : t.w ≤ 2 * s.p (-31999680)
  labels : ∀ z, ((D.region z).card : ℝ) ≤ 2 * s.p 32000
  calibrated : ∀ o ∈ ν.support, ∀ z, Calibrated (V o) z
  precise : ∀ o ∈ ν.support, ∀ p ∈ ν.support,
    |total (V o) / θ o - total (V p) / θ p| ≤ s.p (-6400000000)
  allowance : (Q : ℝ) ≤ s.p 192000
  probe : (∀ o ∈ ν.support, 0 < total (V o)) →
    ∃ (A T L I : Type) (_ : Fintype A) (_ : Fintype L) (_ : Fintype I)
      (Z : L → Type) (_ : ∀ l, Fintype (Z l)) (P : Probe ν V A T)
      (R : Records A L Z) (X : I → A → Bool), Evidence s P R X gain

/-- The slab experiment gives the inequality before replacing the
reference slack by its common upper bound. An identically null total
or a zero at one possible input is covered by the same grid tolerance. -/
theorem local_pressure (h : Test s t ν θ V Q gain)
    (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (hquiet : gain ≤ s.p 64 / s.n * (Q : ℝ)) :
    ν.nav θ (fun o => total (V o)) * (s.p (-31680000) / 2 / 8) ≤
      2 * (2 * s.p 32000) ^ 2 * ν.nav θ (fun o => (V o).slack) + s.p (-6400000000) := by
  by_cases hpos : ∀ o ∈ ν.support, 0 < total (V o)
  · obtain ⟨A, T, L, I, _, _, _, Z, _, P, R, X, he⟩ := h.probe hpos
    have hp := he.probability h.large h.allowance hquiet
    exact (mul_le_mul_of_nonneg_left hp (ν.nav_nonneg hθ (fun o _ => total_nonneg (V o)))).trans
      (P.weighted_proxy hθ hpos h.labels h.calibrated h.precise)
  push Not at hpos
  obtain ⟨p, hp, hz⟩ := hpos
  have hzero := le_antisymm hz (total_nonneg _)
  have hsmall : ν.nav θ (fun o => total (V o)) ≤ s.p (-6400000000) := by
    rw [← ν.mean_const (s.p (-6400000000))]
    apply ν.mono
    intro o ho
    have he := (abs_le.mp (h.precise o ho p hp)).2
    rw [hzero, zero_div, sub_zero] at he
    exact he
  have hsub : s.p (-31680000) ≤ 1 := (s.mono (by decide : (-31680000 : ℤ) ≤ 0)).trans_eq s.pzero
  have hratio : s.p (-31680000) / 2 / 8 ≤ 1 := by linarith
  refine (mul_le_of_le_one_right (ν.nav_nonneg hθ (fun o _ => total_nonneg (V o)))
    hratio).trans (hsmall.trans (le_add_of_nonneg_left ?_))
  exact mul_nonneg (by positivity) (ν.nav_nonneg hθ fun o _ => (V o).slack_nonneg)

theorem slab_charge (P : Test s t ν θ V Q gain)
    (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (hquiet : gain ≤ s.p 64 / s.n * (Q : ℝ))
    (hf : s.p (-640000000) ≤ Λ)
    (hsl : ν.nav θ (fun o => (V o).slack) ≤ Λ) :
    ν.nav θ (fun o => slabBudget t (V o)) ≤ s.p (-255679) * Λ := by
  let W := ν.nav θ (fun o => total (V o))
  have hw : 0 ≤ W := ν.nav_nonneg hθ fun o _ => total_nonneg _
  have hΛ := (s.nn _).trans hf
  have herr : s.p (-6400000000) ≤ s.p 32000 ^ 2 * Λ := by
    have h := mul_le_mul_of_nonneg_left hf (sq_nonneg (s.p 32000))
    rw [sq, s.mul, s.mul] at h
    rw [sq, s.mul]
    exact (s.mono (by decide)).trans h
  have hb : W * s.p (-31680000) ≤ 144 * s.p 32000 ^ 2 * Λ := by
    have h := local_pressure P hθ hquiet
    have hh := mul_le_mul_of_nonneg_left hsl (sq_nonneg (s.p 32000))
    unfold W
    linarith only [h, hh, herr]
  have hw' : W ≤ 144 * s.p 31744000 * Λ := by
    apply le_of_mul_le_mul_right _ (s.positive (-31680000))
    refine hb.trans_eq ?_
    rw [sq, s.mul, mul_right_comm _ Λ, mul_assoc (144 : ℝ) (s.p 31744000), s.mul]
    norm_num
  have hcoeff : 2 * s.p (-31999680) * (144 * s.p 31744000) ≤ s.p (-255679) := by
    rw [mul_mul_mul_comm, s.mul]
    have h := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) * 144 ≤ s.p 1 by linarith only [P.large]) (s.nn (-31999680 + 31744000))
    rw [s.mul] at h
    exact h
  change ν.nav θ (fun o => t.w * total (V o)) ≤ _
  rw [ν.nav_mul]
  refine (mul_le_mul P.width hw' hw (mul_nonneg two_pos.le (s.nn _))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff hΛ

end
end SFM.SlabLocal
