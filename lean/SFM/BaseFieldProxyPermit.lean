module

public import SFM.BaseFieldProxyOffer
public import SFM.SparsePermit

/-!
# Replaying priced sparse observations on later retained rows
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Launches
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths RelativeGain
open InternalPrice Kernels FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν ν' : SlabSlack.Law Ω} {f : Ω → Addr n → ℝ}
  {l paid : List (Addr n)} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {D' : Site ν' f M.target paid ρ P.layout}
  {U : D.Measurements r (scale P k)} {Y : R.Plans P} {S : Sparse.Subdivision s b}
  (B : R.Launches P U Y S) (word : R.PilotWord P U)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)
  {β' : Type} [LinearOrder β'] {r' : α ↪ β'}
  (U' : D'.Measurements r' (scale P k)) {pool : List (Instruction α P.Index)}
  (W : Install.Lookup P.layout.A (RestrictionAudit.expand ρ) pool paid)

theorem proxy_replay (h : Large s n) (hV : Fintype.card V ≤ n+2)
    (hl : l ⊆ paid) (hsub : ν'.support ⊆ ν.support)
    (safe : ∀ o ∈ ν'.support, ¬ B.trials.bad word o)
    (good : ∀ o ∈ ν'.support, ∀ I : Instruction α P.Index, I.anchor ∈ pool →
      I.cost P.layout.A (U'.frame.V o).f (W.phase I) ≤ I.target P.layout.A (U'.frame.V o).f)
    (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (ready : ∀ x t, let J := R.wordJob P Y S B.sized hc hs B.strips word.2.1 word.2.2 j i w x t
      J.T.acts ⊆ pool ∧ ∃ reads, J.ProxyReceipt b (RestrictionAudit.expand ρ) M reads ∧ reads ⊆ paid) :
    R.CellChoice P U'.frame Y S hc hs W.phase j i w pool := by
  have eq (o) (ho : o ∈ ν'.support) : (U'.frame.V o).f = (U.frame.V o).f :=
    (U'.table o ho).trans (U.table o (hsub ho)).symm
  have valid := R.eligible_mono P Y S B.strips (A':=U'.frame) B.valid
    (fun o ho => ⟨o,hsub ho,eq o ho⟩)
  refine R.proxy_cell_offer P U'.frame Y S B.sized hc hs B.strips valid word.2.1 word.2.2
    D'.reply W h hV hl ?_ good j i w ready ?_
  · intro o ho
    exact ⟨_,U'.table o ho⟩
  · intro o ho
    obtain ⟨_,ha,hc'⟩ := B.clear (safe o ho)
    exact R.hit_mono P Y S B.strips j i w _ _ (eq o ho)
      (R.hit P U.frame Y S B.sized B.strips B.valid j i w o ha hc')

end
end SFM.LiveProgress.Reset.Design.Launches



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

theorem proxy_permit (h : Large s n) (hV : Fintype.card V ≤ n+2)
    (hl : l ⊆ paid) (hsub : rows ⊆ ν.support)
    (safe : ∀ o ∈ rows, ¬ B.trials.bad word o)
    (funded : Funded P f ρ paid rows localActs)
    (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (ready : ∀ x t, let J := R.wordJob P Y S B.sized hc hs B.strips word.2.1 word.2.2 j i w x t
      J.T.acts ⊆ localActs ∧ ∃ reads, J.ProxyReceipt b (expand ρ) M reads ∧ reads ⊆ paid) :
    R.StripPermit P M f ρ paid rows Y S hc hs j i w := by
  refine ⟨localActs,funded,fun X pool hpool W hw => ?_⟩
  refine B.proxy_replay word hc hs X.U W h hV (List.Subset.trans hl X.longer)
    (Subset.trans X.keep hsub) (fun o ho => safe o (X.keep ho))
    (X.actual hw) j i w ?_
  intro x t
  obtain ⟨ha,m,hm,hs⟩ := ready x t
  exact ⟨List.Subset.trans ha hpool,m,hm,List.Subset.trans hs X.longer⟩

end
end SFM.LiveProgress.Reset.Design.Launches


