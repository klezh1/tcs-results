module

public import SFM.InternalPricePrimaryBooking

/-!
# Turning a selected list of primary cells into paid comparisons

The unoccupied part of the order is padded without queries. Each
activated comparison then uses the saved phase of its anchor.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths InternalPrice InformationCost FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

abbrev CellIndex {N d : ℕ} (v : Direction N d) :=
  ↥(cells (width v) (grid (FilterMesh.grids N d) v))

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] [Fintype W] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (U : Frame P.layout r (scale P k) Ω)
  (v : Direction (Fintype.card V) d) (index : W → CellIndex v)

omit [Fintype σ] [DecidableEq V] in
theorem primary_padding [DecidableEq W] [Nonempty W]
    (hp : Parity (fun a => (index a).val)) :
    Nonempty (BaseField.Padding P.layout.A
      (fun a => block P.layout (width v) (index a))
      (fun a => prior P.layout (width v) (index a)) P.layout.order) :=
  FilterPilot.padding P.layout hp (width_pos v)

variable (Z : ∀ a, R.offerAt P U ⟨v,index a⟩)
  (x : ∀ a, Region (width v) (index a) P.layout.q)
  (hA : 0 < A) (phase : W → Fin (phases d))
  (T : ∀ a, (R.scenes P U (fun b => ⟨v,index b⟩) Z x hA phase a).Design
    (block P.layout (width v) (index a)))

def primary_recorded
    (ht : ∀ a, (T a).Built (R.scenes P U (fun b => ⟨v,index b⟩) Z x hA phase a).mainWitness
      (prior P.layout (width v) (index a)))
    (hp : Parity (fun a => (index a).val))
    (h : Large s n) (hm : Fintype.card V ≤ n+2) (hs : Fintype.card α ≤ n)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863 * s.p 31999680) (hu : (A:ℝ) ≤ s.p 65)
    {M : Global n} (hM : M.Sized) (hd : Listed M.numbers (Sparse.SceneScale.floor s)⁻¹)
    {l : List (Instruction α P.Index)} {proj : Finset α → Addr n} {paid : List (Addr n)}
    (L : Install.Lookup P.layout.A proj l paid)
    (ha : ∀ a, (T a).acts ⊆ l) :
    (R.primary_booking P U (fun a => ⟨v,index a⟩) Z x hA phase T ht L.phase
      (fun a => L.supports _ (ha a))).Recorded n M proj paid :=
  Booking.recorded _ L
    (R.primary_installed P v hp x hA (fun a => ((Z a).y,phase a)) T ht h hm hs hk hu)
    ha rfl (R.primary_listed P U (fun a => ⟨v,index a⟩) Z hM) hd
    (fun a => R.primary_cost P v (x a) hA ((Z a).y,phase a))

end
end SFM.LiveProgress.Reset.Design
