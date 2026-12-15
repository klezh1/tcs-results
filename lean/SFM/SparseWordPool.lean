module
public import SFM.SparseDesignOffer
public import SFM.EpochCountsBallot

/-!
# The installed pool of a pair of sparse words

The order of the ballots is fixed. A row uses every combination of a
fresh ticket and a stored phase, so membership in the installed pool
does not require the final minimum to be known in advance.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths
open InternalPrice Kernels FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b) {M : Global n} (hm : M.Sized)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)
  {proj : Finset P.Index → Addr n} {l : List (Addr n)}
  (E : R.Elections P Y S M proj l) (a c : R.Cell → Fin M.letters)

def samples : R.Samples P Y :=
  fun j i w => (E j i w).draw.codes.decode (c ⟨j,i,w⟩)

def phases : R.Phases :=
  fun j i w => R.decodedOld P S hm a ⟨j,i,w⟩

abbrev wordPool := R.trialPool P Y S hc hs (R.samples P Y S E c) (R.phases P S hm a)

abbrev wordJob := R.trialJob P Y S hc hs (R.samples P Y S E c) (R.phases P S hm a)

variable {pp : Finset α → Addr n}
  (E' : R.Elections P Y S M (fun x => pp (x.biUnion P.layout.A)) l)
  {pool : List (Instruction α P.Index)} (phase : Instruction α P.Index → ℝ)

theorem accurate (hpool : R.wordPool P Y S hm hc hs E' a c ⊆ pool) (o : Ω)
    (h : ∀ I ∈ pool, I.cost P.layout.A (A.V o).f (phase I) ≤ I.target P.layout.A (A.V o).f)
    (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) :
    (Y j).Accurate i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
      (E' j i w) (c ⟨j,i,w⟩) (R.phases P S hm a j i w) phase (A.V o).f := by
  intro x t
  let J := R.wordJob P Y S hm hc hs E' a c j i w x t
  change J.T.good (A.V o).f phase
  intro I hi
  rw [J.atoms]
  exact h I (hpool (R.contains P Y S hc hs (R.samples P Y S E' c)
    (R.phases P S hm a) j i w x t hi))

end
end SFM.LiveProgress.Reset.Design

