module

public import SFM.InternalPriceGeometry
public import SFM.InternalPriceNodeReference
public import SFM.InternalPriceNodeInstall
public import SFM.InformationCostLargePrice
public import SFM.LiveProgressController

/-!
# Internal price tests from the live controller receipts

The original visit pays the affine terms on the current restriction.
Activation can reuse the same terms and geometry. Only its pilot record
and measured payment are additional inputs.
-/

@[expose] public section
namespace SFM.Prior.Control.Receipts
open Finset InformationCost LiveProgress RestrictionAudit LiveProgress.Reset CenterUpdate InternalPrice
open scoped Classical
noncomputable section

variable {n T d : ℕ} {s : Budget.Scale}
    {Ω β σ V κ : Type} [Fintype Ω] [Fintype σ] [Fintype V] [Fintype κ]
    [DecidableEq V] [LinearOrder β] {J : Ground n → Type}
    {M : FiniteMenu.Global n} {x : Ω → {f : SetAt n → ℝ // IsSubmodular f}}
    (B : Type) [Fintype B] {u : Node T Ω J} {hu : u.positive}
    {g : Ground n} {E : Epoch g Ω} {ha : E.admitted (u.rows hu) s}
    {H : Current s V Ω σ κ} {k : κ} {R : Design H k n d}
    {P : H.Active (Fin E.restriction.size)} {r : Fin E.restriction.size ↪ β}
    {C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction P.layout}
    {U : C.site.Measurements r (Design.scale P k)} {Y : R.Plans P}
    (D : Receipts M x u hu E R P Y)
    (h : U.frame.Positive) (O : P.OnRows U.frame)
    (hp : U.frame.PaidTerms M (fun a => (x a).val) u.paid)
    (large : Large s n) (hc : Fintype.card H.Survivor ≤ n)

include D O hp large hc

theorem internal_reference :
    PhysicalTests.{0,0,0,0,0,0,0,0,0,0,0,0,0} s (testsAt M x B s u hu)
      (U.frame.reference.family h) := by
  have hm : Fintype.card (Fin E.restriction.size) ≤ n :=
    (Fintype.card_fin _).trans_le E.restriction.size_le
  exact reference_prices_at_node M x B s u hu E ha C U h D.time D.registered D.stable R.size
    (P.price_gap k) (P.price_width k) (P.price_depth large.reserve_price hm)
    (O.control U.frame.reference h) hp P.price_size hc

variable {W : Type} [Fintype W] [DecidableEq W]

theorem internal_motion (A : BaseField.Execution U.frame s W) (z : Ω)
    {a : ℤ} (pay : A.plan.Payment a) (ha' : a ≤ 384)
    (hs : ∀ o ∈ U.frame.ν.support, A.Shared z o)
    (L : (A.setup z).Record P.layout.A (expand E.restriction.labels) M u.paid)
    (hcut : Fintype.card (A.setup z).Address ≤ n^48) :
    PhysicalTests.{0,0,0,0,0,0,0,0,0,0,0,0,0} s (testsAt M x B s u hu)
      ((A.plan.setting pay).family h) := by
  have hm : Fintype.card (Fin E.restriction.size) ≤ n :=
    (Fintype.card_fin _).trans_le E.restriction.size_le
  exact execution_prices_at_node M x B s u hu E ha C U A z pay ha' h D.time
    D.registered D.stable R.size (P.price_gap k) (P.price_width k)
    (P.price_depth large.reserve_price hm) (O.control (A.plan.setting pay) h)
    D.complete hp hs P.price_size hc L hcut

end
end SFM.Prior.Control.Receipts
