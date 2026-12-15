module

public import SFM.LiveProgressPrices
public import SFM.InternalPriceBundle
public import SFM.InternalPricePhysical
public import SFM.PriceTransportTest

/-!
# The numerical margins for the tilted price estimate

The tail, width, internal contrast error and exterior Lipschitz constant
are properties of the whole live history. The remaining inputs come from
the same price experiments that will supply the three signed readings.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack
noncomputable section

variable (s : Budget.Scale)

theorem tilt_eq : tilt (s.p 32000) = s.p (-128000) := by
  rw [tilt, pow_succ, pow_succ, sq, s.mul, s.mul, s.mul, div_eq_iff (s.positive _).ne',
    s.mul]
  exact s.pzero.symm

theorem tilt_small : tilt (s.p 32000) ≤ 1 := by
  rw [tilt_eq, ← s.pzero]
  exact s.mono (by decide)

theorem tilt_positive : 0 < tilt (s.p 32000) := by
  rw [tilt_eq]
  exact s.positive _

variable {α ι σ β Ω F J E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  [Fintype F] [Nonempty F]

namespace Frame
variable (A : Frame D r t Ω) (G : Geometry D t A.p F)

structure Sizes : Prop where
  tail : (A.N : ℝ) ≤ s.p 160001
  width : t.w ≤ s.p (-31999679)
  error : G.contrastError ≤ s.p (-32607999)
  lip : G.lip ≤ s.p 1

variable {A G s}

theorem Sizes.internal (P : A.Sizes s G) :
    G.internalRate (tilt (s.p 32000)) ≤ s.p (-32127678) := by
  have hw := mul_le_mul_of_nonneg_left P.width (tilt_positive s).le
  rw [tilt_eq, s.mul] at hw
  have he := P.error.trans (s.mono (show (-32607999 : ℤ) ≤ -128000 + -31999679 by decide))
  have hc := mul_le_mul_of_nonneg_right (tilt_small s) G.contrast_nn
  unfold Geometry.internalRate
  rw [tilt_eq] at hc ⊢
  linarith only [hw, he, hc, s.nn (-128000 + -31999679),
    s.step_le (show (-128000 : ℤ) + -31999679 < -32127678 by decide)]

theorem Sizes.transport (P : A.Sizes s G) (hc : 1 ≤ s.p 1025 * t.κ) :
    tilt (s.p 32000) * G.lip ≤ t.κ / 4 := by
  have he := mul_le_mul_of_nonneg_left P.lip (tilt_positive s).le
  rw [tilt_eq, s.mul] at he
  have hk : s.p (-1025) ≤ t.κ := by
    apply le_of_mul_le_mul_left _ (s.positive 1025)
    rw [s.mul]
    exact s.pzero.le.trans hc
  rw [tilt_eq]
  linarith only [he, hk, s.step_le (show (-128000 : ℤ) + 1 < -1025 by decide),
    s.nn (-128000 + 1)]

theorem Sizes.tail_cost (P : A.Sizes s G) :
    64 * A.N * s.p 32000 * s.p (-31680000) ≤ tilt (s.p 32000) := by
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right P.tail (s.nn 32000)) (s.nn (-31680000))
  rw [s.mul, s.mul] at he
  rw [tilt_eq]
  linarith only [he, s.step_le (show (160001 : ℤ) + 32000 + -31680000 < -128001 by decide),
    s.step_le (show (-128001 : ℤ) < -128000 by decide), s.nn (-128001)]

theorem Sizes.exceptional (P : A.Sizes s G) :
    8 * A.N * G.internalRate (tilt (s.p 32000)) ≤ tilt (s.p 32000) := by
  have he := mul_le_mul P.tail P.internal (G.internalRate_nn (tilt_positive s).le) (s.nn _)
  rw [s.mul] at he
  have ht := s.step_le (show (160001 : ℤ) + -32127678 < -128000 by decide)
  rw [← tilt_eq] at ht
  linarith only [he, ht, s.nn (160001 + -32127678)]

theorem Sizes.measured (P : A.Sizes s G) (H : Family D r t Ω J)
    (hc : InternalPrice.priceCap H ≤ s.p 32001000) :
    G.internalRate (tilt (s.p 32000)) * slabFactor D t H.R ≤ 1 / s.p 32000 ^ 3 := by
  have hf : 0 ≤ slabFactor D t H.R := by
    have := H.R_nonneg
    have := t.w_pos
    have := t.g₀_pos
    unfold slabFactor
    positivity
  have hh : slabFactor D t H.R ≤ s.p 32001000 := by
    unfold InternalPrice.priceCap at hc
    linarith only [hc, hf]
  have he := mul_le_mul P.internal hh hf (s.nn _)
  rw [s.mul] at he
  exact he.trans ((s.mono (by decide)).trans_eq (InternalPrice.Rates.inv_cube s).symm)

namespace Setting
variable (S : A.Setting J) (s : Budget.Scale) (T : Tests E) (h : A.Positive)

structure PriceTests : Prop where
  inside : InternalPrice.InternalTests.{_, _, _, _, _, _, _, 0, 0, 0, 0} s T (S.family h) ∨
    InternalPrice.PhysicalTests.{_, _, _, _, _, _, _, 0, 0, 0, 0, 0, 0} s T (S.family h)
  outside : PriceTransport.ExteriorTest.{_, _, _, _, _, _, _, 0, 0, 0, 0, 0} s T (S.family h)

namespace PriceTests
variable {S s T h} (P : S.PriceTests s T h)
include P

theorem cap : InternalPrice.priceCap (S.family h) ≤ s.p 32001000 := by
  rcases P.inside with i | i
  swap
  · exact i.cap
  cases i with
  | run src _ _ _ _ _ _ _ _ _ _ => exact src.cap

theorem edge : (S.family h).EdgeControl (s.p 32000) (s.p (-31680000)) :=
  P.inside.elim (fun i => i.edge) (fun i => i.edge)

theorem reserve : 1 ≤ s.p 1025 * t.κ := by
  cases P.outside with
  | mk _ _ _ hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hc

theorem margins (sz : A.Sizes s G) :
    (S.family h).Margins G (s.p 32000) (s.p (-31680000)) := by
  have hk := s.step_le (show (0 : ℤ) < 32000 by decide)
  rw [s.pzero] at hk
  exact ⟨by linarith only [hk], s.nn _, sz.transport P.reserve, sz.tail_cost,
    sz.exceptional, sz.measured _ P.cap⟩

theorem readings (hq : T.quiet s) : Nonempty ((S.family h).Signals (s.p 32000)) := by
  obtain ⟨_, he⟩ := P.outside.exterior hq
  exact P.inside.elim (fun i => i.signals hq he) (fun i => i.signals hq he)

end PriceTests
end Setting
end Frame
end
end SFM.LiveProgress
