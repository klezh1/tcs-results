module

public import SFM.InternalPriceSparseBooking
public import SFM.InternalPriceCanonical
public import SFM.RestrictionAuditPrePower
public import SFM.RelativeGainDyadic
public import SFM.BaseFieldRecord

/-!
# The common record on a selected sparse parity

A zero strip probability and a positive dyadic probability both have
entries in the original numerical menu. The paid phase of each anchor
is reused in all of its interleavings.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity PressureAssembly BaseField InternalPrice InformationCost
open FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y)
  (j : Entries V κ n) (i : R.Groups j)
  (S : Sparse.Subdivision s b) (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n) (x t : Rows (n^2) → Fin (R.phaseCount j i))
  {M : Global n}

theorem sparse_listed (hM : M.Sized) (h : Large s n) (w : Rows (n^2)) :
    Listed M.numbers ((R.windows P A Y Q j i).prob w) := by
  have hn := h.hn
  obtain ⟨a,ha,he⟩ := Plan.in_menu A (Q j) M i
    ((Plan.series_limit (R.sheets.limit j.1) j.2.1 i.1).trans
      (hM.receipt_depth (by omega))) w
  exact ⟨a,ha,he.symm⟩

def booking_recorded (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863 * s.p 31999680)
    (hM : M.Sized) (hd : Listed M.numbers (Sparse.SceneScale.floor s)⁻¹)
    {a : List (Instruction α P.Index)} {proj : Finset α → Addr n} {paid : List (Addr n)}
    (L : Install.Lookup P.layout.A proj a paid)
    (ha : ∀ w, (R.sparseJob P A Y Q j i S hc hs x t w).T.acts ⊆ a) :
    (R.booking P A Y Q j i S hc hs x t L.phase (fun w => L.supports _ (ha w))).Recorded
      n M proj paid :=
  Booking.recorded _ L (R.booking_installed P A Y Q j i S hc hs x t h hm hk) ha rfl
    (R.sparse_listed P A Y Q j i hM h) hd (R.booking_cost P A Y Q j i S hc hs x t)

end
end SFM.LiveProgress.Reset.Design
