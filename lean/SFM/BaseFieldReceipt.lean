module

public import SFM.BaseFieldRecord
public import SFM.InternalPriceReceipts

/-!
# The two price readings for a family of insertions

The unchanged order is measured separately. Every insertion uses its
own execution, in both tests, with the phase record already paid at
the current node. The interior exchange tests are derived from the
actual menus and the current graph.
-/

@[expose] public section
namespace SFM.Prior.Control.Receipts
open Finset InformationCost LiveProgress RestrictionAudit LiveProgress.Reset
open CenterUpdate InternalPrice BaseField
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

/-- The two forms of the exterior experiment on the common live frame. -/
structure Outside (B : Type) [Fintype B] (h : U.frame.Positive) : Prop where
  reference : PriceTransport.ExteriorTest.{0,0,0,0,0,0,0,0,0,0,0,0} s
    (testsAt M x B s u hu) (U.frame.reference.family h)
  motion : ∀ {W : Type} [Fintype W] [DecidableEq W] (A : Execution U.frame s W) (z : Ω)
    (pay : A.plan.Payment 200), (∀ o ∈ U.frame.ν.support, A.Shared z o) → A.Covers z →
    (A.setup z).Record P.layout.A (expand E.restriction.labels) M u.paid →
    Fintype.card (A.setup z).Address ≤ n^48 →
    (∀ w, FiniteMenu.Listed (FiniteMenu.Global.stockAt n).numbers (A.p w)) →
    PriceTransport.ExteriorTest.{0,0,0,0,0,0,0,0,0,0,0,0} s
      (testsAt M x B s u hu) ((A.plan.setting pay).family h)

variable (outside : Outside (ha := ha) B h)
include D O hp large hc outside

theorem priced_reference : U.frame.reference.PriceTests s (testsAt M x B s u hu) h :=
  ⟨Or.inr (D.internal_reference (ha := ha) B h O hp large hc), outside.reference⟩

variable {W : Type} [Fintype W] [DecidableEq W]
    {B' Z : W → Type} [∀ w, Fintype (B' w)] [∀ w, DecidableEq (B' w)]
    [∀ w, Fintype (Z w)] {A : ∀ w, Scene (Fin E.restriction.size) P.Index (B' w) (Z w)}
    {l : W → List P.Index} {S : ∀ w, (A w).Design (l w)}
    {p : W → Finset (Fin E.restriction.size)} {X : U.frame.Windows W} {L : ℝ}
    (F : Booking S X p s) (Q : Padding P.layout.A l p P.layout.order)
    (pay : F.Funding L)
    (Z₀ : F.Recorded n M (expand E.restriction.labels) u.paid) (hs : M.Sized)
    (hl : ∀ w, FiniteMenu.Listed (FiniteMenu.Global.stockAt n).numbers (X.prob w))

include Z₀ hs hl in
theorem priced : F.Priced Q pay (testsAt M x B s u hu) h := by
  intro v hv
  let A' := F.execution hv Q
  obtain ⟨z,_⟩ := RelativeGain.Rows.nonempty U.frame.ν
  have hf := F.payment hv Q pay
  have ht : ∀ o ∈ U.frame.ν.support, A'.Shared z o :=
    fun o _ => Q.shared U.frame (F.book hv) z o
  obtain ⟨Z'⟩ := Z₀.reads large.reserve_price hs hv Q z
  have hk := Z₀.cut large.reserve_price hv Q z
  exact ⟨Or.inr (D.internal_motion (ha := ha) B h O hp large hc A' z hf (by decide) ht Z' hk),
    outside.motion A' z hf ht (Z₀.covers hv Q z) Z' hk hl⟩

include F Q pay Z₀ hs hl in
theorem present (G : Deck S P.layout.leader) :
    Presented (G.pair X) s (testsAt M x B s u hu) h L :=
  F.present Q pay (D.priced (ha := ha) B h O hp large hc outside F Q pay Z₀ hs hl) G

end
end SFM.Prior.Control.Receipts
