module
public import SFM.SparseProgramDeck
public import SFM.SparseBoardSlots
public import SFM.LiveProgressOffer

/-!
# The tile offered to the sparse launch

For a fixed ticket and pair of phases at every row, the physical
window jobs induce precisely the two sides used by the experiment.
The group bound is uniform across supports and phase choices.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity PressureAssembly BaseField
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

abbrev Fresh (V : Type) [Fintype V] (n : ℕ) := Option (Sparse.FieldIndex n (Fintype.card V))

abbrev Stored (V : Type) [Fintype V] (d : ℕ) := Core V d ⊕ Sparse.Slot (Fintype.card V)

abbrev MaskIndex (P : H.Active α) (n d : ℕ) :=
  Sparse.Board.Fields P.Index (Fresh V n) (Stored V d)

def groupLimit (P : H.Active α) (n d b : ℕ) :=
  28 * BaseField.Slots.mult (MaskIndex P n d) * b

abbrev Clock := Plan.Clock A (Q j) i (R.prepared P j i S hc)
  (Sparse.reference P.layout hs) x t

theorem clock [Nonempty α] : Nonempty (R.Clock P A Y Q j i S hc hs x t) :=
  Plan.clock A (Q j) i (R.prepared P j i S hc) (Sparse.reference P.layout hs) x t

variable (E : R.Clock P A Y Q j i S hc hs x t)

def tile : R.Tile P A Y Q j i (b:ℝ) where
  L := E.left.side
  M := E.right.side
  g := groupLimit P n d b
  sides := Plan.clock_sides A (Q j) i (R.prepared P j i S hc)
    (Sparse.reference P.layout hs) x t E S.positive rfl
  slots := R.grouped_slots P j i S (by
    intro g
    refine ⟨x g.1,t g.1,?_⟩
    intro l v hv v' hv'
    exact Plan.clock_slot A (Q j) i (R.prepared P j i S hc)
      (Sparse.reference P.layout hs) x t E g l hv hv')

end
end SFM.LiveProgress.Reset.Design
