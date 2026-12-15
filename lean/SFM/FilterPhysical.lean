module

public import SFM.FilterSweepBase
public import SFM.FilterControl
public import SFM.BaseFieldLive
public import SFM.RestrictionAuditSite
public import SFM.RelativeGainPrior

/-!
# Conditional matching at the actual measured minor

The physical launch retains just positive rows. On those rows the
minimizer bits in the measured window tables are the ambient bits at
the surviving representatives. Normalizing the retained law can only
increase the joint discrepancy, so the current graph certificates
suffice for every family of windows.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Epoch
open Finset Slab LiveProgress Movement Resample FilterSweep InformationCost
open scoped Classical
noncomputable section

variable {n : ℕ} {Ω ι σ β W : Type} [Fintype Ω] [Fintype ι] [Fintype σ]
    [DecidableEq ι] [LinearOrder β]
    {g : Ground n} (E : Epoch g Ω) {μ ν : Law Ω} {s : Budget.Scale}
    (ha : E.admitted ν s)
    {f : Ω → Finset (Fin n) → ℝ}
    {K : Finset (Kernels.Form (Finset (Fin n)))} {paid : List (Finset (Fin n))}
    {D : Layout (Fin E.restriction.size) ι σ} {r : Fin E.restriction.size ↪ β} {t : Slab.Scale ι}
    (H : Site.Reached (supported ν E.keep (E.retained_pos ν s ha)) f K paid E.restriction D)
    (V : H.site.Measurements r t)

theorem launch_distance (i j : Fin E.restriction.size) :
    RelativeGain.distance ν E.keep (fun i : Fin E.restriction.size =>
      bits (fun a => designated (f a)) (E.address i)) i j =
      V.frame.distance i j := by
  refine (trim_distance ν E.keep _ i j).symm.trans ?_
  exact RelativeGain.Rows.distances V.frame.ν
    (show V.frame.ν = PriceTransport.Channel.restrict ν (trim ν E.keep)
      (trim_pos _ _ (E.retained_pos ν s ha)) from rfl)
    (fun o => (V.frame.V o).X) _ (E.launch_bit H V) i j

theorem launch_crossings {C N : ℕ} (F : Bounds s (Index n) n C N)
    (P : FilterSweep.Store (Index n) n)
    (U : FilterSweep.Control.Tick (fun a => designated (f a)) s μ ν E P)
    (hc : ¬U.continues)
    (calibrated : FilterBirth.Valid (bits (fun a => designated (f a))) Sum.inl s n μ)
    (prior : ∀ a, 0 < ν.p a → 0 < μ.p a)
    (B : V.frame.Windows W) (h : V.frame.Positive) {sep : ℝ}
    (hsep : s.p (-32000065) ≤ sep) :
    BaseField.Crossings s (B.tables h) univ V.frame.distance sep (s.p 17) := by
  let Y := fun a => designated (f a)
  let e : Fin E.restriction.size ↪ Index n :=
    ⟨E.address,fun _ _ he => Sum.inr.inj (E.live.origin_injective (g.origin_injective he))⟩
  have ready := ((U.exited hc).2.2.resolve_left (not_not.mpr ha)).2.2
  have hs (a : ↥V.frame.ν.support) : E.keep a.val ∧ 0 < ν.p a.val :=
    (mem_supported ν E.keep (E.retained_pos ν s ha) a.val).mp a.property
  refine ready.base F calibrated (B.tables h) univ e V.frame.distance ?_ Subtype.val
    (fun a => prior _ (hs a).2) (fun a => (hs a).1) ?_ hsep
  · intro i j
    refine le_trans ?_ (E.launch_distance ha H V i j).le
    change _ ≤ gap E.keep (bits Y (e i)) (bits Y (e j)) ν.p / prob ν.p E.keep
    exact (le_div_iff₀ (E.retained_pos ν s ha)).mpr
      (mul_le_of_le_one_right (gap_nonneg E.keep (bits Y (e i)) (bits Y (e j)) ν.nonneg)
        (prob_le_one ν.nonneg ν.total _))
  · intro a i
    have hb := E.launch_bit H V i a.val a.property
    change i ∈ (V.frame.V a.val).X ↔ bits (fun a => designated (f a)) (E.address i) a.val = true
    by_cases hh : i ∈ (V.frame.V a.val).X <;>
      cases hx : bits (fun a => designated (f a)) (E.address i) a.val <;>
        simp [Posterior.bit,flag,hx,hh] at hb ⊢

end
end SFM.RestrictionAudit.Epoch
