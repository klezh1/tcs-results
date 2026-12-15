module

public import SFM.FiniteMenuLedgerUse
public import SFM.FilterPrimaryFiber

/-!
# Source measurements for stored comparison receipts

The chance of retaining a primary window can only decrease when rows
are removed. A window that was absent in the original launch therefore
needs no paid anchor list. The source measurements themselves are also
available on each later support carrying a common observation.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh InformationCost
open Sparse.Parity FiniteMenu FiniteMenu.Catalogue InternalPrice RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (M : Global n) (f : Ω → Addr n → ℝ) (ρ : RestrictionAudit.Labels (Fin n) α)
  (paid : List (Addr n)) (rows : Finset Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)

variable {R P M f ρ} {l : List (Addr n)} {ν : SlabSlack.Law Ω}
    {D : Site ν f M.target l ρ P.layout} {r : α ↪ ℕ}
    (U : D.Measurements r (scale P k))

omit [DecidableEq V] in
include U in
theorem source_of (hl : l ⊆ paid) (hs : rows ⊆ ν.support) :
    Source (k := k) P M f ρ paid rows := by
  intro μ m hx hp reply
  exact ⟨D.extend reply (List.Subset.trans hl hp) (hx.trans hs),r,
    ⟨U.extend reply (List.Subset.trans hl hp) (hx.trans hs)⟩⟩

omit [DecidableEq V] [Fintype σ] in
theorem unfunded_empty :
    Funded P f ρ paid rows [] :=
  by
    refine ⟨⟨fun _ => 0,?_,?_⟩,?_⟩ <;> simp

theorem permit_of_absent (R : Design H k n d) (w : Window V d)
    (hs : rows ⊆ ν.support) (hw : ¬R.kept P U.frame w) :
    R.PrimaryPermit P M f ρ paid rows w := by
  refine ⟨[],unfunded_empty _ _,?_⟩
  intro X _ _ _ _ h
  exact (hw (R.previously_kept P U X.U (X.keep.trans hs) w h)).elim

omit [DecidableEq V] in
theorem Source.inspect {f : Ω → Addr n → ℝ}
    (h : Source (k := k) P M f ρ paid rows)
    {μ : SlabSlack.Law Ω} {m : List (Addr n)}
    (hx : μ.support ⊆ rows) (hp : paid ⊆ m) (reply : Reply μ f M.target m) :
    ∃ X : Inspection (k := k) P M f ρ paid rows, X.μ = μ ∧ X.m = m := by
  obtain ⟨D,r,⟨V⟩⟩ := h μ m hx hp reply
  exact ⟨⟨μ,m,hx,hp,D,r,V⟩,rfl,rfl⟩

end
end SFM.LiveProgress.Reset.Design
