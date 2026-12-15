module
public import SFM.SparseLaunchSubset
public import SFM.FiniteMenuLedger

/-!
# Issuing a permit for a newly purchased sparse row

After the fixed invoices are paid, the permit remains valid for any
retained subset and every subsequent jointly calibrated lookup that
still covers this row's candidate anchors.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Launches
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths RelativeGain
open InternalPrice Kernels FiniteMenu FiniteMenu.Catalogue InformationCost RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Addr n → ℝ}
  {l paid : List (Addr n)} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)} {Y : R.Plans P} {S : Sparse.Subdivision s b}
  (B : R.Launches P U Y S) (word : R.PilotWord P U)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)
  {rows : Finset Ω} {localActs : List (Instruction α P.Index)}

theorem permit (h : Large s n) (hV : Fintype.card V ≤ n+2)
    (hl : l ⊆ paid) (hsub : rows ⊆ ν.support)
    (safe : ∀ o ∈ rows, ¬ B.trials.bad word o)
    (funded : Funded P f ρ paid rows localActs)
    (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (ready : ∀ x t, let J := R.wordJob P Y S B.sized hc hs B.strips word.2.1 word.2.2 j i w x t
      J.T.acts ⊆ localActs ∧ ∃ reads, J.Receipts (expand ρ) M reads ∧ reads ⊆ paid) :
    R.StripPermit P M f ρ paid rows Y S hc hs j i w := by
  refine ⟨localActs,funded,fun X pool hpool W hw => ?_⟩
  refine B.replay word hc hs X.U W h hV (List.Subset.trans hl X.longer)
    (Subset.trans X.keep hsub) (fun o ho => safe o (X.keep ho))
    (X.actual hw) j i w ?_
  intro x t
  obtain ⟨ha,m,hm,hs⟩ := ready x t
  exact ⟨List.Subset.trans ha hpool,m,hm,List.Subset.trans hs X.longer⟩

end
end SFM.LiveProgress.Reset.Design.Launches

