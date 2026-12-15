module
public import SFM.FilterPrimarySelected

/-!
# Primary offers survive further tests

An extension can change the incumbent, current greedy ordering, or
retained law. Agreement of the physical restriction suffices for
agreement of its normalized value table on every surviving row.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k))
  {β' : Type} [LinearOrder β'] {r' : α ↪ β'}
  {ν' : SlabSlack.Law Ω} {m : List (Addr n)}
  {D' : Site ν' f M.target m ρ P.layout}
  (U' : D'.Measurements r' (scale P k)) (sub : ν'.support ⊆ ν.support)

omit [DecidableEq V] in
include sub in
theorem fiber_table (o : Ω) (ho : o ∈ ν'.support) :
    (U'.frame.V o).f = (U.frame.V o).f :=
  (U'.table o ho).trans (U.table o (sub ho)).symm

omit [DecidableEq V] in
include sub in
theorem pilot_oracle (o : Ω) (ho : o ∈ ν'.support) :
    Sparse.oracle U'.frame o = Sparse.oracle U.frame o := by
  rw [Sparse.oracle,Sparse.oracle,fiber_table P U U' sub o ho]

include sub in
theorem previously_kept (w : Window V d) (h : R.kept P U'.frame w) :
    R.kept P U.frame w := by
  obtain ⟨⟨o,ho,hp⟩,hx⟩ := h
  rw [pilot_oracle P U U' sub o ho] at hp
  exact ⟨⟨o,sub ho,hp⟩,hx⟩

def laterOffer {w : Window V d} (T : R.offerAt P U.frame w) :
    R.offerAt P U'.frame w where
  y := T.y
  on_grid := T.on_grid
  lower := T.lower
  upper := T.upper
  depth := T.depth
  cap := T.cap
  positive o ho := by rw [pilot_oracle P U U' sub o ho]; exact T.positive o (sub ho)
  accept o ho := by rw [pilot_oracle P U U' sub o ho]; exact T.accept o (sub ho)
  exact o ho := by rw [pilot_oracle P U U' sub o ho]; exact T.exact o (sub ho)
  cell := T.cell

end
end SFM.LiveProgress.Reset.Design
