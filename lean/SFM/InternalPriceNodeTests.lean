module

public import SFM.InternalPriceNode

/-!
# Executing a measured order change at a work node

The posterior, ordinary gain menu and all physical tables are obtained
from the present state. The two internal tests use only the installed
record, paid affine terms, and the geometry and budget bounds.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset InformationCost RestrictionAudit LiveProgress RelativeGain InternalPrice
open scoped Classical
noncomputable section

variable {n T : ℕ} {Ω : Type} [Fintype Ω] {H : Ground n → Type}
    (M : FiniteMenu.Global n) (x : Ω → {f : SetAt n → ℝ // IsSubmodular f})
    (B : Type) [Fintype B] (s : Budget.Scale) (u : Node T Ω H) (hu : u.positive)
    {g : Ground n} (E : Epoch g Ω) (ha : E.admitted (u.rows hu) s)
    {ι σ β : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [LinearOrder β]
    {D : Slab.Layout (Fin E.restriction.size) ι σ}
    {r : Fin E.restriction.size ↪ β} {t : Slab.Scale ι}
    (C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction D)
    (V : C.site.Measurements r t)
    {W : Type} [Fintype W] [DecidableEq W]

theorem execution_prices_at_node
    (A : BaseField.Execution V.frame s W) (z : Ω)
    {a : ℤ} (pay : A.plan.Payment a) (ha' : a ≤ 384)
    (h : V.frame.Positive)
    (ht : ((source T Ω H).now u).time ≤ T)
    (hb : ∃ b, ∀ o, E.keep o ↔ ∀ j, b ≤ j → j ≤ ((source T Ω H).now u).time →
      ¬ ((source T Ω H).now u).fresh j o)
    (stable : E.Stable (fun o => designated (x o).val) (u.rows hu) s)
    (hn : s.n = n)
    (hg : t.g₀⁻¹ ≤ s.p 32000705) (hw : t.w⁻¹ ≤ s.p 31999681)
    (hd : (D.depth : ℝ) ≤ s.p 1)
    (hedge : ((A.plan.setting pay).family h).EdgeControl (s.p 32000) (s.p (-31680000)))
    (hp : ∀ U ∈ RestrictionAudit.complete D E.restriction.labels, U ∈ u.paid)
    (Y : V.frame.PaidTerms M (fun o => (x o).val) u.paid)
    (hs : ∀ o ∈ V.frame.ν.support, A.Shared z o)
    (hsize : ∀ i, (D.region i).card ≤ FilterTail.slabSize s)
    (hc : Fintype.card σ ≤ n)
    (R : (A.setup z).Record D.A (expand E.restriction.labels) M u.paid)
    (hcut : Fintype.card (A.setup z).Address ≤ n^48) :
    PhysicalTests.{0,0,0,0,0,0,0,0,0,0,0,0,0} s (testsAt M x B s u hu)
      ((A.plan.setting pay).family h) := by
  have data := price_source_at_node M x s u hu E ha C V (A.plan.setting pay) h
    ht hb stable hn hg hw hd (A.plan.setting_cap pay h ha') hedge
  exact A.candidates z E.restriction.labels x B u hu pay h data Y R C.site.reply hs
    (fun o ho => (V.table o ho).trans (FiniteMenu.Local.table_eq E.restriction.labels (x o).val))
    E.restriction.size_le (hp _ (empty_mem D E.restriction.labels)) hsize hd hc hcut

end
end SFM.Prior.Control
