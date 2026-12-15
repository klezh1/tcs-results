module

public import SFM.RepairLossProxy
public import SFM.BaseFieldFactor
public import SFM.SparseSceneVolume
import Mathlib.Tactic.Positivity

/-!
# The surrogate invoice preserves the original guarantee

The transport side of the trial is unchanged. In the loss account
the replacement term uses the very same twice-residual allowance.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots
noncomputable section

private theorem proxy_account {x y z U V C r d k g a w S L H : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hc : 0 ≤ C) (hr : 0 ≤ r) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (ha : 1 ≤ a) (hg : g ≤ k*a)
    (hw : w ≤ 2*y) (hs : S ≤ U*x + d*g*V*y) (hl : L ≤ C*y)
    (hh : H ≤ g * (C * (y + r*z))) :
    w + 16*L + 2*z + (S + (L + H)) / a ≤
      (4 + 17*C + U + d*k*V + k*C*(1+r)) * (x + y + z) := by
  have ha' := zero_lt_one.trans_le ha
  have hS : S/a ≤ U*x + d*k*V*y := by
    rw [div_le_iff₀ ha']
    refine hs.trans ?_
    have ht := mul_le_mul_of_nonneg_right hg (show 0 ≤ d * V * y by positivity)
    linarith only [ht,le_mul_of_one_le_right (mul_nonneg hu hx) ha]
  have hL : L/a ≤ C*y :=
    (div_le_iff₀ ha').mpr (hl.trans (le_mul_of_one_le_right (mul_nonneg hc hy) ha))
  have hH : H/a ≤ k*C*(y+r*z) := by
    rw [div_le_iff₀ ha']
    refine hh.trans ((mul_le_mul_of_nonneg_right hg (by positivity)).trans_eq ?_)
    ring
  rw [add_div,add_div]
  have h₁ : x ≤ x + y + z := by linarith only [hy,hz]
  have h₂ : y ≤ x + y + z := by linarith only [hx,hz]
  have h₃ : z ≤ x + y + z := by linarith only [hx,hy]
  have h₄ : y + r*z ≤ (1+r)*(x+y+z) := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hr]
  linarith only [hw,hl,hS,hL,hH,h₂,h₃,mul_le_mul_of_nonneg_left h₁ hu,
    mul_le_mul_of_nonneg_left h₂ hc,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ d*k*V by positivity),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg hk hc)]

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    [Fintype Z'] {R : Scene α ι B Z} {P : Finset α} {l : List ι}
    {f : Finset α → ℝ}

variable [Nonempty Z] {W : R.Witness Z'} {T : R.Design l}
    {d : ℕ} {a : ℝ} {t : Instruction α ι → ℝ}

def Design.proxyM (T : R.Design l) (f : Finset α → ℝ) (P : Finset α)
    (t : Instruction α ι → ℝ) :=
  R.proxy f P l + 16 * measuredBill R.atom f (stored t) T.collection +
    2 * R.h * R.gap f P l

theorem Design.le_proxyM (T : R.Design l) (hs : R.Segment P l) (ho : R.Ordered l)
    (hf : IsSubmodular f) (t : Instruction α ι → ℝ) : T.M f P t ≤ T.proxyM f P t :=
  add_le_add (add_le_add (proxy_bounds hs ho hf).1 le_rfl) le_rfl

variable [Nonempty Z']

omit [Nonempty Z] in
theorem Design.Built.quoted_quality (h : T.Built W P) (hs : R.Segment P l) (ho : R.Ordered l)
    (hf : IsSubmodular f) (ht : T.good f t) (hd : Nat.clog 2 (R.positions l) ≤ d)
    (ha : 1 ≤ a) (hk : (R.keys.length:ℝ)^2 ≤ (28 * mult Z)^2 * a)
    {w : ℝ} (hw : w ≤ 2 * R.residual f P l) :
    w + 16 * measuredBill R.atom f (stored t) T.collection + 2 * R.h * R.gap f P l +
      T.L f t / a ≤ factor W d *
      (W.J f P l + R.residual f P l + R.h * Folds.gap (R.localTable f P l) R.F R.G) := by
  have hc := ht.initial
  have hx := hs.J_nn W hf ho
  have hy := hs.residual_nn hf
  have hz := mul_nonneg (R.tracks.positive.le.trans R.pitch) (R.gap_nn P l hf)
  have hu := (bill_le (fun I hi => hc I (List.mem_append_left _ hi))).trans
    ((h.sort f hf).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (R.costAt_mono hd) hy)))
  have hv := (bill_le (fun I hi => hc I
    (List.mem_append_right _ (List.mem_append_left _ hi)))).trans (h.collect f hf)
  have hw' := (bill_le (fun I hi => hc I
    (List.mem_append_right _ (List.mem_append_right _ hi)))).trans (h.cross f hf)
  rw [costAt,Nat.cast_pow] at hu
  rw [T.l_eq,mul_assoc 2]
  exact proxy_account hx hy hz (tieCoefficient_nn W) R.coefficient_nn R.collectionFactor_nn
    (mul_nonneg (by norm_num) (show 0 ≤ mult Z from Nat.cast_nonneg _))
    (Nat.cast_nonneg d) (sq_nonneg _) ha hk hw hu hv hw'

theorem Design.Built.proxy_quality (h : T.Built W P) (hs : R.Segment P l) (ho : R.Ordered l)
    (hf : IsSubmodular f) (ht : T.good f t) (hd : Nat.clog 2 (R.positions l) ≤ d)
    (ha : 1 ≤ a) (hk : (R.keys.length:ℝ)^2 ≤ (28 * mult Z)^2 * a) :
    T.proxyM f P t + T.L f t / a ≤ factor W d *
      (W.J f P l + R.residual f P l + R.h * Folds.gap (R.localTable f P l) R.F R.G) := by
  exact h.quoted_quality hs ho hf ht hd ha hk (proxy_bounds hs ho hf).2

end
end SFM.BaseField.Scene

