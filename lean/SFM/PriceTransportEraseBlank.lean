module
public import SFM.FiniteMenuLedgerSource
public import SFM.SparseCellChoice

/-! # No installation for a window without an active coordinate -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField Sparse.Parity FiniteMenu FiniteMenu.Catalogue
open InternalPrice RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (M : Global n) (f : Ω → Addr n → ℝ) (ρ : RestrictionAudit.Labels (Fin n) α)
  (paid : List (Addr n)) (rows : Finset Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)


theorem inactive_permit (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (hem : ¬ (localSet (Sparse.activeSet (H.G.outside j.1) (lift P))
      P.layout.q (R.height j i) i.2 w).Nonempty) :
    R.StripPermit P M f ρ paid rows Y S hc hs j i w := by
  refine ⟨[],unfunded_empty _ _,fun X pool _ U _ => ?_⟩
  apply CellChoice.blank
  intro o _
  exact (Y j).blank (Sparse.oracle X.U.frame o) i (fun hh => hem (mem_filter.mp hh).2)

end
end SFM.LiveProgress.Reset.Design
