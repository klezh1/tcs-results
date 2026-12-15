module

public import SFM.PriceTransportSeries
public import SFM.InternalPricePilotLottery

/-!
# A common exterior sampler for changes of order

The terms are the actual cuts of all installed comparison pilots.
Weighting every cut by its own radius makes the pathwise transport
tariff equal to the sum of the original tariffs. All windows are
sampled together. The result is oriented from the new orders back
to the old ones and is subtracted from the absolute draw.
-/

@[expose] public section
namespace SFM.PriceTransport.Adjustment
open Finset Slab SlabSlack MeasuredSample InternalPrice.PilotRoute
open scoped Classical
noncomputable section

structure Entry (α ι : Type) where
  cut : Cut α ι
  weight : ℝ
  radius : ℝ

variable {α β ι J : Type} [DecidableEq α] [DecidableEq ι] [Fintype ι] [Fintype J]
  (A : ι → Finset α) (φ : Finset α → Finset β) (r : J → Entry α ι)

def table (φ : Finset α → Finset β) (f : Table β) (U : Finset α) :=
  f (φ U) - f (φ ∅)

def weights (j : J) (_ : Table β) := (r j).weight

def caps (j : J) (f : Table β) :=
  (r j).radius * (r j).cut.volume A (table φ f)

def tariff := Mixture.total (weights r) (caps A φ r)

def parts (j : J) : PairDraw (Table β) (Option ι) :=
  Pass.draw A (r j).cut.pre (r j).cut.parts (r j).cut.mask some none (table φ)
    (Pilot.sign (r j).cut.forward) (fun _ _ => 0)

def draw : PairDraw (Table β) (Option ι) :=
  Mixture.mix (parts A φ r) (weights r) (caps A φ r) none (fun _ _ => 0)

structure Legal (e : Entry α ι) : Prop where
  positive : 0 < e.radius
  nn : 0 ≤ e.weight
  valid : e.cut.Valid

def Fits (D : Option ι → Option ι → ℝ) (e : Entry α ι) :=
  ∀ w ∈ e.cut.parts, ∀ i ∈ w, ∀ j ∈ w, D (some j) (some i) ≤ e.radius

variable {A φ r} {f : Table β} (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : IsSubmodular (table φ f)) (hr : ∀ j, Legal (r j))

include ha hf hr

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
theorem cap_nonneg (j : J) : 0 ≤ caps A φ r j f :=
  mul_nonneg (hr j).positive.le ((r j).cut.nonneg A _ ha hf)

omit [Fintype J] in
theorem valid : Mixture.Valid (parts A φ r) (weights r) (caps A φ r) (point f) := by
  refine ⟨fun _ => Pass.valid _ _ _ _ _ _ _ _ _ _, fun j _ _ => (hr j).nn, ?_⟩
  intro j x hx
  rw [in_point.mp hx]
  exact cap_nonneg ha hf hr j

theorem law : (draw A φ r).Valid (point f) := (valid ha hf hr).mix _ _

theorem nonneg : 0 ≤ tariff A φ r f := (valid ha hf hr).nonneg (by simp)

theorem bound {D : Option ι → Option ι → ℝ} (hd : ∀ j, Fits D (r j))
    (i : Fin (draw A φ r).n) :
    let d := draw A φ r
    |d.coeff f i| * D (d.left f i) (d.right f i) ≤ tariff A φ r f := by
  refine (valid ha hf hr).bound D ?_ none (fun _ _ => 0) f (by simp) i
  intro j x hx k
  rw [in_point.mp hx]
  exact Pass.bound _ _ _ _ some none _ (Pilot.sign (r j).cut.forward) _ D
    (hr j).positive.le (hd j) (by simp [Pilot.sign]; split <;> simp) f
    ((r j).cut.nonneg A _ ha hf) k

theorem mean (i : Option ι) :
    (draw A φ r).mean f i = ∑ j, (r j).weight * (parts A φ r j).mean f i := by
  refine (valid ha hf hr).mean ?_ none (fun _ _ => 0) f (by simp) i
  intro j x _ hz k
  exact Pass.zero _ _ _ _ some none _ _ _ _
    ((mul_eq_zero.mp hz).resolve_left (hr j).positive.ne') k

end
end SFM.PriceTransport.Adjustment
