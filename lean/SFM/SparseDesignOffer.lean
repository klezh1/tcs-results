module
public import SFM.SparseDesignReadings

/-!
# One physical row of an actual public sparse design

The dividing square, the depth and the distortion are all taken
from the same physical installation used in the cost estimates.
No exposed ticket or word is selected separately by a hidden row.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths
open InternalPrice Kernels FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters
open InformationCost
open scoped Classical
noncomputable section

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

include S hm in
theorem square_listed (h : Large s n) : Listed M.numbers ((b:ℝ)^2) := by
  have hh := (Nat.pow_le_pow_left (S.bound h.actual) 2).trans
    (hm.finite_power (by decide) (by have := h.two; omega))
  exact ⟨_, M.fraction hh (show 1 ≤ M.bound from Nat.succ_pos _), by simp⟩

include valid v hm in
theorem choose_offer (h : Large s n) (hV : Fintype.card V ≤ n+2)
    (hl : l ⊆ paid)
    (ht : ∀ o ∈ A.ν.support, ∃ off, (A.V o).f = fun B => z o (proj B)-off)
    (ready : (Y j).Ready i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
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
  exact (Y j).choose_public i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    b (E j i w) code old W v (by have := h.two; omega) hl
    (fun o => (A.V o).submodular) ht (fun o ho => valid o ho j i w) S.positive rfl
    (sparseRate_nn n) (fun _ _ => h.sparse_rate hV hi R.tick _)
    (square_listed S hm h) ready good hit

end
end SFM.LiveProgress.Reset.Design

