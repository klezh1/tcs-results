module

public import SFM.LiveProgressMargins

/-!
# Paying the exposure of all settings and the reference

All price experiments see the same measured fields. The reference
has exactly zero ordering loss. The only losses to count in the other
settings are the averages over the activation tapes. The tariff that
enters the slack estimate is bounded by a polynomial in the common
exposure, range constant and binary depth.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack Competitor Transport
noncomputable section

variable {α ι σ β Ω F I E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  [Fintype F] [Nonempty F]

namespace Frame
variable (A : Frame D r t Ω) (s : Budget.Scale) {T : Tests E} {h : A.Positive}
  {J : I → Type*} (S : ∀ i, A.Setting (J i)) (G : Geometry D t A.p F)

theorem reference_loss (o : Ω) :
    A.reference.μ.mean (fun j => orderLoss (A.V o) (A.reference.b o j)) = 0 := by
  change A.reference.μ.mean (fun _ => orderLoss (A.V o) (A.V o).b) = 0
  rw [Law.mean_const, orderLoss, loss, reference_score]
  exact sub_self _

structure Exposure (L : ℝ) : Prop where
  nn : 0 ≤ L
  fields : ∀ o ∈ A.ν.support, G.energy (A.V o) ≤ L * A.B o
  orders : ∀ i, ∀ o ∈ A.ν.support,
    (S i).μ.mean (fun j => orderLoss (A.V o) ((S i).b o j)) ≤ L * A.B o
  sizes : ∃ P : ℝ, 1 ≤ P ∧ (G.d : ℝ) + 1 ≤ P ∧ G.C + 1 ≤ P ∧ L ≤ P ∧
    128 * P ^ 3 ≤ s.p 1

variable {A s S G} {L : ℝ}

theorem Exposure.tariff (P : A.Exposure s S G L) :
    4 * G.tariff (tilt (s.p 32000)) L ≤ s.p 1 := by
  obtain ⟨p, hp, hd, hc, hl, hmax⟩ := P.sizes
  have hp' := zero_le_one.trans hp
  have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp
  have hp3 : p ≤ p ^ 3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_left hp' hp2
  have hm : G.multiplier ≤ 4 * p := mul_le_mul_of_nonneg_left hd (by norm_num)
  have hrate : G.lossRate (tilt (s.p 32000)) + G.fieldRate ≤ 21 * p ^ 2 := by
    have hmul := mul_le_mul hm (show 5 * G.C + 2 ≤ 5 * p by linarith only [hc])
      (by linarith only [G.nonneg] : 0 ≤ 5 * G.C + 2) (by positivity : 0 ≤ 4 * p)
    unfold Geometry.lossRate Geometry.fieldRate
    linarith only [hmul, tilt_small s, hp2]
  have hmul := mul_le_mul hrate hl P.nn (by positivity : 0 ≤ 21 * p ^ 2)
  unfold Geometry.tariff
  linarith only [hmul, hmax, hm, hp3, hp']

theorem Exposure.reference (P : A.Exposure s S G L) (h : A.Positive) :
    (A.reference.family h).Exposure G L := by
  refine ⟨P.nn, ?_, P.fields⟩
  intro o ho
  exact (A.reference_loss o).le.trans (mul_nonneg P.nn (A.nonneg o ho))

theorem Exposure.setting (P : A.Exposure s S G L) (h : A.Positive) (i : I) :
    ((S i).family h).Exposure G L :=
  ⟨P.nn, P.orders i, P.fields⟩

theorem Setting.PriceTests.certify {K : Type*} {U : A.Setting K}
    (P : U.PriceTests s T h) (hq : T.quiet s) (sz : A.Sizes s G)
    (hexp : (U.family h).Exposure G L)
    (htariff : 4 * G.tariff (tilt (s.p 32000)) L ≤ s.p 1) :
    Nonempty (U.Readings s h G) := by
  obtain ⟨σ⟩ := P.readings hq
  exact ⟨⟨L, s.p (-31680000), hexp, P.margins sz, P.edge, σ, htariff⟩⟩

end Frame
end
end SFM.LiveProgress
