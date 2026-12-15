module
public import SFM.BaseFieldProxyPermit
public import SFM.SparseRowWord

/-! # A reusable permit with its ordinal word exposed -/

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


set_option maxHeartbeats 650000 in
theorem proxy_permit_word (h : Large s n) (hV : Fintype.card V ≤ n+2)
    (hl : l ⊆ paid) (hsub : rows ⊆ ν.support)
    (safe : ∀ o ∈ rows, ¬ B.trials.bad word o)
    (funded : Funded P f ρ paid rows localActs)
    (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (ready : ∀ x t, let J := R.wordJob P Y S B.sized hc hs B.strips word.2.1 word.2.2 j i w x t
      J.T.acts ⊆ localActs ∧ ∃ reads, J.ProxyReceipt b (expand ρ) M reads ∧ reads ⊆ paid)
    (v : Region (R.height j i) i.2 w P.layout.q) :
    let L := Repair.Port.window P.layout.A (R.height j i) (number i.2 w) P.layout.q
      P.layout.order (Sparse.reference P.layout hs).all (Sparse.reference P.layout hs).nodup v
    ∃ a : Repair.Port.Word (selected (R.height j i) i.2 w P.layout.q P.layout.order).length,
      Funded P f ρ paid rows (a.map (fun I => (L.push I).anchor)) ∧
      ∀ (X : Inspection (k:=k) P M f ρ paid rows) (pool : List (Instruction α P.Index)),
        a.map (fun I => (L.push I).anchor) ⊆ pool →
          ∀ W : Install.Lookup P.layout.A (expand ρ) pool X.m, X.Accurate W →
            R.CellChoice P X.U.frame Y S hc hs W.phase j i w pool := by
  intro L
  let x := R.samples P Y S B.strips word.2.2
  let old := R.phases P S B.sized word.2.1
  refine ⟨R.rowWord P Y S hc hs x old j i w,?_⟩
  have eh := R.rowPool_word P Y S hc hs x old j i w v
  suffices ∀ a, R.rowPool P Y S hc hs x old j i w = a →
      Funded P f ρ paid rows a ∧
      ∀ (X : Inspection (k:=k) P M f ρ paid rows) (pool : List (Instruction α P.Index)),
        a ⊆ pool → ∀ W : Install.Lookup P.layout.A (expand ρ) pool X.m, X.Accurate W →
            R.CellChoice P X.U.frame Y S hc hs W.phase j i w pool from this _ eh
  intro a ha
  subst a
  have sub : R.rowPool P Y S hc hs x old j i w ⊆ localActs := by
    intro I hi
    obtain ⟨⟨r,t⟩,hr⟩ := (Install.member I).mp hi
    exact (ready r t).1 hr
  refine ⟨funded.restrict sub (List.Subset.refl _) (Subset.refl _),fun X pool hpool W hw => ?_⟩
  refine B.proxy_replay word hc hs X.U W h hV (List.Subset.trans hl X.longer)
    (Subset.trans X.keep hsub) (fun o ho => safe o (X.keep ho))
    (X.actual hw) j i w ?_
  intro r t
  obtain ⟨_,m,hm,hmp⟩ := ready r t
  exact ⟨List.Subset.trans (R.rowPool_mem P Y S hc hs x old j i w r t) hpool,m,hm,
    List.Subset.trans hmp X.longer⟩

end
end SFM.LiveProgress.Reset.Design.Launches

