module

public import SFM.LiveProgressMaximum

/-!
# Allowing the extra matching coefficient in primary pressure

The price proof bounds four times each setting's expected slack.
Consequently twice the common maximum is still an admissible envelope.
This absorbs the whole primary contribution in the exchange estimate,
even when a polynomially growing matching coefficient occurs. The
primary subtotal does not occur in the unit decomposition.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack
noncomputable section

namespace Allowance
open Budget

/-- The original exchange and slab terms and the unit sum are preserved.
The base records its contribution after removing the extra coefficient. -/
def envelope (s : Budget.Scale) (v : Charges) : Charges where
  slack := 2 * v.slack
  slab := v.slab
  base := s.p (-31) * v.base
  exchange := v.exchange
  endpoint := v.endpoint
  transport := v.transport
  cap := v.cap
  slack_nn := mul_nonneg zero_le_two v.slack_nn
  slab_nn := v.slab_nn
  base_nn := mul_nonneg (s.nn _) v.base_nn
  exchange_nn := v.exchange_nn
  endpoint_nn := v.endpoint_nn
  transport_nn := v.transport_nn
  cap_nn := v.cap_nn
  total := v.total

theorem combine (s : Budget.Scale) (v : Charges)
    (hs : v.slab ≤ s.p (-255679) * v.slack)
    (hb : v.base ≤ s.p (-96) * v.slack + s.p (-319) * v.slab)
    (he : v.exchange ≤ v.base + s.p (-7) * v.slack)
    (hl : 2 * v.slack ≤ s.p 1 * (v.exchange + v.slab) + s.p (-63999))
    (hr : v.endpoint + v.transport ≤ s.p 1 * (v.exchange + v.slab) + s.p (-63999))
    (hc : v.cap ≤ s.p 65 * (v.transport + v.exchange)) :
    Stagnant s (envelope s v) := by
  refine ⟨?_, ?_, ?_, hl, hr, hc⟩
  · exact hs.trans (mul_le_mul_of_nonneg_left (by
      change v.slack ≤ 2 * v.slack
      linarith only [v.slack_nn]) (s.nn _))
  · have hx := mul_le_mul_of_nonneg_left hb (s.nn (-31))
    rw [mul_add, ← mul_assoc, ← mul_assoc, s.mul, s.mul] at hx
    refine hx.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (s.nn _))
      (mul_le_mul_of_nonneg_right (s.mono (by decide)) v.slab_nn))
    change v.slack ≤ 2 * v.slack
    linarith only [v.slack_nn]
  · have hv : v.slab ≤ v.slack := hs.trans
      (mul_le_of_le_one_left v.slack_nn ((s.mono (by decide)).trans_eq s.pzero))
    have ht := mul_le_mul_of_nonneg_left hv (s.nn (-319))
    have ha := mul_le_mul_of_nonneg_right
      (s.step_le (show (-96 : ℤ) < -7 by decide)) v.slack_nn
    have hu := mul_le_mul_of_nonneg_right
      (s.step_le (show (-319 : ℤ) < -7 by decide)) v.slack_nn
    change v.exchange ≤ s.p (-31) * v.base + s.p (-7) * (2 * v.slack)
    linarith only [he, hb, ha, hu, ht, mul_nonneg (s.nn (-31)) v.base_nn,
      mul_nonneg (s.nn (-7)) v.slack_nn]

end Allowance

variable {α ι σ β Ω I F : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
  [Fintype F] [Nonempty F] [DecidableEq F]

namespace Frame
variable (A : Frame D r t Ω) (s : Budget.Scale)
  [Fintype I] {J : I → Type*} (S : ∀ i, A.Setting (J i)) (h : A.Positive)
  (G : Geometry D t A.p F)

theorem half_price {K : Type*} (U : A.Setting K) (z : U.Readings s h G) :
    U.expected ≤ A.upper s / 2 := by
  have he := A.ν.nav_nonneg h (fun o _ => A.endpoint_nn o)
  have ht := mul_nonneg t.κ_pos.le (A.ν.nav_nonneg h (fun o _ => U.paid_nn G o))
  linarith only [U.price_bound s h G z, U.expected_nn h, he, ht]

theorem double_max_le (R : A.reference.Readings s h G)
    (Z : ∀ i, (S i).Readings s h G) : 2 * A.maximum s S ≤ A.upper s := by
  have hf : s.p (-640000000) ≤ A.upper s / 2 := by
    have hp := s.step_le (show (-640000000 : ℤ) < -63999 by decide)
    unfold upper
    linarith only [hp, s.nn (-640000000), mul_nonneg (s.nn 1) (A.combined_nn h)]
  have hm := A.max_le s S hf (A.half_price s h G _ R)
    (fun i => A.half_price s h G _ (Z i))
  linarith only [hm]

end Frame
end
end SFM.LiveProgress
