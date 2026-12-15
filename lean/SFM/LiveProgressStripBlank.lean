module

public import SFM.SparseCanonProgram
public import SFM.FiniteMenuLedgerSource

/-! # Empty sparse rows require no installed anchors. -/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K m b : ℕ} {q : ι → ℝ}
  {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K m h R ζ U ε b) (i : Families K) (w : Rows m)
  (he : ¬Nonempty (Region (R i.1) i.2 w q))

include he

theorem blank_mass (x : P.Ticket i w) (f : Finset ι → ℝ) : P.mass i w f x = 0 := by
  rw [← P.gap_local]
  have h (a : Finset (Region (R i.1) i.2 w q)) : a = ∅ :=
    eq_empty_of_forall_notMem fun y _ => he ⟨y⟩
  rw [h (P.negativeMask i w x),h (P.positiveMask i w x)]
  simp only [Folds.gap,inter_self,union_self]
  ring

theorem blank_bill (f : Finset ι → ℝ) : P.survey.bill f i w = 0 := by
  rw [P.integral]
  exact sum_eq_zero fun x _ => mul_eq_zero_of_right _ (P.blank_mass i w he x f)

end
end SFM.Sparse.Parity.Plan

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

theorem blank_strip (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (he : ¬Nonempty (Region (R.height j i) i.2 w P.layout.q)) :
    R.StripPermit P M f ρ paid rows Y S hc hs j i w := by
  refine ⟨[],unfunded_empty _ _,fun X pool _ U _ => ?_⟩
  exact CellChoice.blank R P X.U.frame Y S hc hs U.phase j i w pool
    (fun _ _ => (Y j).blank_bill i w he _)

end
end SFM.LiveProgress.Reset.Design
