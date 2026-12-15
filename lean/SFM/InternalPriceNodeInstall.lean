module

public import SFM.InternalPriceNodeTests
public import SFM.InternalPriceInstallRecord

/-!
# Reading the chosen pilot words at a work node

Installed anchors supply all cut measurements. No extra reader or
enumeration of the exchanges in a rectangle is required.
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

theorem installed_prices_at_node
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
    {P : ℕ} (R : Install.Reserve s n P) (hM : M.Sized)
    (F : Install.Family s n (A.acts z))
    {l : List (BaseField.Instruction (Fin E.restriction.size) ι)}
    (L : Install.Lookup D.A (expand E.restriction.labels) l u.paid)
    (hk : ∀ w, ∀ I ∈ A.acts z w, I.anchor ∈ l)
    (he : ∀ w, ∀ I ∈ A.acts z w, A.phase z w I = L.phase I)
    (hw' : ∀ w, FiniteMenu.Listed M.numbers (A.p w))
    (hi : FiniteMenu.Listed M.numbers (A.d z)⁻¹) :
    PhysicalTests.{0,0,0,0,0,0,0,0,0,0,0,0,0} s (testsAt M x B s u hu)
      ((A.plan.setting pay).family h) := by
  obtain ⟨record⟩ := Install.record (A.setup z) F R L hM hk he hw' hi
  exact execution_prices_at_node M x B s u hu E ha C V A z pay ha' h ht hb stable hn hg hw hd
    hedge hp Y hs hsize hc record (Install.cut_limit (A.setup z) F R)

end
end SFM.Prior.Control
