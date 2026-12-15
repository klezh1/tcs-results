module

public import SFM.LiveProgressBilling
public import SFM.LiveProgressRebase

/-!
# One cap for the frozen visit and all live rows

The calibration lower estimate is proved directly on the visit prior
to construction of the frame. The numerical upper estimate transfers
to any frame that uses that same charge.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection

open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress LiveProgress.Reset MeasuredSample InformationCost
open scoped Classical
noncomputable section

variable {L Ω κ : Type} [Fintype L] [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n (mesh s)) (ρ : Labels (Fin n) (Fin m))
    (B : PriceTransport.Model (Fin m) (Fin n) ℕ κ (Field m (mesh s)))
    (U : Finset (Fin m)) (j : ℕ)

local notation "V" => J.priceVisit D ρ B U j

variable {α ι σ : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {A : Slab.Layout α ι σ} {r : α ↪ ℕ} {t : Slab.Scale ι} {e : J.active.Index ≃ ι}
    {w : Field m (mesh s) → ι → ℝ} {a : B.Bank (mesh s)} {z : Setup.Stamp (Fin n)}
    {f : Table (Fin n)} {v : Slab.Visit A r} {l : History (Fin n)}

local notation "dist" => boosted J.active k (s.p (-14912000))

theorem price_calibrated (h : Large s n) (hm : Fintype.card (Index m) ≤ n+2)
    (hv : (V).Valid) (hr : (V).Ready l a z)
    (hf : IsSubmodular f) (hg : (V).Good f a z)
    (he : Evaluates (J.model D ρ) dist t e w f v) :
    Transport.W t.cost (Slab.balanced v.g) ≤ z.cost f := by
  rw [← he.transport]
  exact J.price_pays D ρ B U j h hm hv hr hf hg

variable [Fintype σ]

theorem price_pilot {O : Type} (F : Frame A r t O) (x : O → Table (Fin n))
    (h : Large s n) (hm : Fintype.card (Index m) ≤ n+2) (hm' : m ≤ n)
    (hg : ∀ o ∈ F.ν.support, (V).Good (x o) a z)
    (hc : ∀ o ∈ F.ν.support, F.M o = z.cost (x o))
    (he : ∀ o ∈ F.ν.support, Evaluates (J.model D ρ) dist t e w (x o) (F.V o)) :
    F.PilotCap s w := by
  have hz := model_count h hm
  have ha : Fintype.card (Fin m) ≤ n := (Fintype.card_fin _).le.trans hm'
  refine ⟨Model.multiplier (Fin m) (Field m (mesh s)) (Threshold.levels n) (Threshold.rounds n),
    (price_factor n:ℝ),((mesh s):ℝ),2*s.p 64+1+16,Threshold.allowance n,
    Threshold.allowance_one n,Threshold.allowance_small h,Model.multiplier_nn _ _ _ _,
    Nat.cast_nonneg _,?_,Threshold.mesh_le (D.depth_bound h),Threshold.multiplier h ha hz,
    ?_,price_lip s n,Threshold.fields hz,?_⟩
  · linarith only [s.nn 64]
  · rw [price_factor,Nat.cast_pow]; exact le_rfl
  · intro o ho
    have hh := (hg o ho).hit.2
    rw [hc o ho]
    exact hh.trans_eq (Evaluates.ceiling (o := o) (A := F) (he o ho)
      ((V).schedule a) (2*s.p 64+1+16))

end
end SFM.CenterUpdate.Host.Epoch.Projection
