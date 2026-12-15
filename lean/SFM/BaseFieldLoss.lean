module

public import SFM.BaseFieldFit
public import SFM.BaseFieldWithin
public import SFM.PriceTransportRevenue

/-!
# Charging collection to its measured cap

A pilot valid on the actual list pays for the original score loss
of every rearrangement preserving tile interiors. The projected
labels can be the physical atoms themselves.
-/

@[expose] public section
noncomputable section
namespace SFM.PriceTransport.Pilot
open Finset Interleave SFM.PriceTransport.Path BaseField.Slots

variable {α ι I T : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]
    [Fintype I] [DecidableEq I] [DecidableEq T] (p : Pilot ι)
    (A : ι → Finset α) {f : Finset α → ℝ} (P : Finset α)
    {u v : List ι} (π : ι → I) (x : I) {D : I → I → ℝ}

include x in
/-- Applying the calibrated draw to a Lipschitz score vector. -/
theorem scan_loss (hf : IsSubmodular f) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hu : u.Nodup) (tile : ι → T) (hs : Separates p.mask u tile p.len)
    (hw : Within tile u v) (hd : p.FitsOn u (fun i j ↦ D (π i) (π j)))
    {K : ℝ} (hk : 0 ≤ K) (q : I → ℝ) (hq : ∀ i j, |q i - q j| ≤ K * D i j) :
    |priceScan A π f P q u - priceScan A π f P q v| ≤ K * p.cap A P u f := by
  let τ (_ : Unit) := f
  let recd (_ : Unit) (_ : p.Outcome) := 0
  let d := p.draw A P u v π x τ recd
  have hf' : ∀ w ∈ (point ()).support, IsSubmodular (τ w) := fun _ _ ↦ hf
  have hv : d.Valid (point ()) := p.valid A P u v π x τ ha hf' recd
  have hb (j : Fin d.n) :
      |d.coeff () j| * (K * D (d.left () j) (d.right () j)) ≤ K * p.cap A P u f := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (p.bound_on A P u v π x τ ha hf' recd hw.perm D hd () (by simp) j) hk
  have he (i : I) : d.mean () i =
      Pass.coordinate A P π f u i - Pass.coordinate A P π f v i :=
    p.mean_actual A P u v π x τ ha hf' recd hu hw.perm tile hs hw () (by simp) i
  have h₁ := PairDraw.dot_bound (D := fun i j ↦ K * D i j) hv hb hq
  have h₂ := PairDraw.dot_bound (D := fun i j ↦ K * D i j) hv hb (z := -q)
    (fun i j ↦ by simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using hq i j)
  simp only [he,Pi.neg_apply,neg_mul,mul_sub,sum_neg_distrib,sum_sub_distrib,scan_dot] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

end SFM.PriceTransport.Pilot
end

