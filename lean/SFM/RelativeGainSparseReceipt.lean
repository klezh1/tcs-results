module

public import SFM.RelativeGainData
public import SFM.InternalPriceSparseRecord
public import SFM.SparseDesignFunding
public import SFM.SparseProgramTile
public import SFM.PriceTransportErasePhase
public import SFM.PriceTransportEraseReceipt

/-!
# A recorded sparse tile in the common price catalog

Each row uses the same winning phase throughout the insertion family.
Its physical paid list is fixed before the two sides are interleaved.
The common list need only contain the acts for the chosen positive-probability rows.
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

open Sparse.Parity

variable (outside : Outside (ha := ha) B h)
include D O hp large hc outside

theorem present_sparse (Q : Strips.Decisions U.frame Y) {b : ℕ}
    (j : Design.Entries V κ n) (i : R.Groups j)
    (S : Sparse.Subdivision s b) (hd : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
    (hs : Fintype.card (Fin E.restriction.size) ≤ n) (y t : Rows (n^2) → Fin (R.phaseCount j i))
    (G : R.Clock P U.frame Y Q j i S hd hs y t)
    (hv : Fintype.card V ≤ n+2)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863 * s.p 31999680)
    (hM : M.Sized) (hl : FiniteMenu.Listed M.numbers (Sparse.SceneScale.floor s)⁻¹)
    {a : List (Instruction (Fin E.restriction.size) P.Index)}
    (L : Install.Lookup P.layout.A (expand E.restriction.labels) a u.paid)
    (hacts : ∀ w, 0 < (R.windows P U.frame Y Q j i).prob w →
      (R.sparseJob P U.frame Y Q j i S hd hs y t w).T.acts ⊆ a)
    (he : Fintype.card (Design.Entries V κ n) ≤ overhead n ^ 16)
    (hf : Embedding.factor P.Index (Design.Coordinates V κ n d) (Design.Distortion V d)
      ≤ s.p 1 / 32)
    (hm : ∀ o ∈ U.frame.ν.support, U.frame.B o = R.total P U.frame Y Q o)
    (hw : ∀ o ∈ U.frame.ν.support, ∀ w, R.Winner P U.frame Y Q j i S hd hs y t L.phase w o) :
    Presented (R.tile P U.frame Y Q j i S hd hs y t G).pair
      s (testsAt M x B s u hu) h ((overhead n : ℝ)^256) := by
  obtain ⟨pad⟩ := Sparse.Parity.row_padding P.layout i.2 (n^2) (R.sparseBands P j i).positive
  have legal : ∀ w, (R.sparseJob P U.frame Y Q j i S hd hs y t w).T.supports L.safe :=
    fun _ I _ => L.valid I
  let F := R.booking P U.frame Y Q j i S hd hs y t L.safe legal
  have pay := R.booking_funding P U.frame Y Q j i S hd hs y t L.safe legal large he O hf hm
    (fun o ho w => R.safe_winner P U.frame Y Q j i S hd hs y t L w o (hacts w) (hw o ho w))
  let Z := F.reachable L.filled (R.booking_installed P U.frame Y Q j i S hd hs y t large hv hk)
    hacts rfl (R.sparse_listed P U.frame Y Q j i hM large) hl
    (R.booking_cost P U.frame Y Q j i S hd hs y t)
  exact D.presentActive (ha := ha) B h O hp large hc outside F pad pay Z hM
    (R.sparse_listed P U.frame Y Q j i (FiniteMenu.Global.sized_at n) large) G

end
end SFM.Prior.Control.Receipts
