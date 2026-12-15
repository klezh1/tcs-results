module

public import SFM.BaseFieldProxyPublic
public import SFM.SparseCellOffer

/-!
# From sparse proxy comparisons to actual row choices
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths
open InternalPrice Kernels FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters
open InformationCost
open scoped Classical
noncomputable section

section Candidate
variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b) {M : Global n} (hm : M.Sized)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)
  {proj : Finset α → Addr n} {l paid : List (Addr n)}
  {pool : List (Instruction α P.Index)}
  (E : R.Elections P Y S M (fun x => proj (x.biUnion P.layout.A)) l)
  (valid : R.Eligible P A Y S M _ l E)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
  (old : R.Word j i) (code : Fin M.letters)
  {z : Ω → Addr n → ℝ} (v : Reply A.ν z M.target paid)
  (W : Install.Lookup P.layout.A proj pool paid)

include valid v hm in
theorem choose_proxy_offer (h : Large s n) (hV : Fintype.card V ≤ n+2)
    (hl : l ⊆ paid)
    (ht : ∀ o ∈ A.ν.support, ∃ off, (A.V o).f = fun B => z o (proj B)-off)
    (ready : (Y j).ProxyReady i w (R.prepared P j i S hc) (Sparse.reference P.layout hs) b
      (E j i w) code old (pool:=pool) (paid:=paid))
    (good : ∀ o ∈ A.ν.support, (Y j).Accurate i w (R.prepared P j i S hc)
      (Sparse.reference P.layout hs) (E j i w) code old W.phase (A.V o).f)
    (hit : ∀ o ∈ A.ν.support, R.Hit P A Y S E j i w o old code) :
    ∃ a e, let x := (E j i w).draw.codes.decode code a
      ∀ o ∈ A.ν.support, (Y j).acceptable i w (oracle A o) x.1 ∧
        (¬ (∀ u ∈ A.ν.support, R.bills P A Y j i w u = 0) →
          (Y j).offer i w (R.prepared P j i S hc) (Sparse.reference P.layout hs) b W.phase
            (A.V o).f x (old e) ≤ (12*sparseRate n) * R.rowBudget P A j i w o) := by
  have hi := (Fintype.card_le_of_injective _ (Sparse.leader_injective P.layout)).trans hs
  exact (Y j).proxy_public i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    b (E j i w) code old W v (by have := h.two; omega) hl
    (fun o => (A.V o).submodular) ht (fun o ho => valid o ho j i w)
    (sparseRate_nn n) (fun _ _ => h.sparse_rate hV hi R.tick _)
    (square_listed S hm h) ready good hit



end Candidate

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b) {M : Global n} (hm : M.Sized)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)
  {proj : Finset α → Addr n} {l paid : List (Addr n)}
  {pool : List (Instruction α P.Index)}
  (E : R.Elections P Y S M (fun x => proj (x.biUnion P.layout.A)) l)
  (valid : R.Eligible P A Y S M _ l E)
  (a c : R.Cell → Fin M.letters)
  {z : Ω → Addr n → ℝ} (v : Reply A.ν z M.target paid)
  (W : Install.Lookup P.layout.A proj pool paid)

include valid v in
theorem proxy_cell_offer (h : Large s n) (hV : Fintype.card V ≤ n+2)
    (hl : l ⊆ paid)
    (ht : ∀ o ∈ A.ν.support, ∃ off, (A.V o).f = fun B => z o (proj B)-off)
    (good : ∀ o ∈ A.ν.support, ∀ I : Instruction α P.Index, I.anchor ∈ pool →
      I.cost P.layout.A (A.V o).f (W.phase I) ≤ I.target P.layout.A (A.V o).f)
    (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (ready : ∀ x t, let J := R.wordJob P Y S hm hc hs E a c j i w x t
      J.T.acts ⊆ pool ∧ ∃ reads, J.ProxyReceipt b proj M reads ∧ reads ⊆ paid)
    (hit : ∀ o ∈ A.ν.support, R.Hit P A Y S E j i w o (R.phases P S hm a j i w) (c ⟨j,i,w⟩)) :
    R.CellChoice P A Y S hc hs W.phase j i w pool := by
  have hg (o : Ω) (ho : o ∈ A.ν.support) :
      (Y j).Accurate i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
        (E j i w) (c ⟨j,i,w⟩) (R.phases P S hm a j i w) W.phase (A.V o).f := by
    intro x t
    let J := R.wordJob P Y S hm hc hs E a c j i w x t
    change J.T.good (A.V o).f W.phase
    intro I hi
    rw [J.atoms]
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hi
    exact good o ho I.anchor (by
      rw [I.anchor_anchor]
      exact (ready x t).1 (List.mem_map_of_mem hI))
  obtain ⟨x,t,hh⟩ := R.choose_proxy_offer P A Y S hm hc hs E valid j i w
    (R.phases P S hm a j i w) (c ⟨j,i,w⟩) v W h hV hl ht ready hg hit
  let b := R.samples P Y S E c j i w x
  exact ⟨b.1,b.2,R.phases P S hm a j i w t,fun _ => (ready x t).1,hh⟩

end
end SFM.LiveProgress.Reset.Design


