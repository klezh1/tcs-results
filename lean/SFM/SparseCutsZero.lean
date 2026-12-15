module
public import SFM.SparseCutsCover
public import SFM.SparseProgramTile

/-! # Every fresh field is zero outside its active labels -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (D : Design H k n d) (P : H.Active α)
  (j : Entries V κ n)

theorem fresh_zero (i : P.Index) (hi : i ∉ Sparse.activeSet (H.G.outside j.1) (lift P))
    (t : Fresh V n) : D.fresh P j t i = 0 := by
  have he : lift P i ∈ H.G.outside j.1 :=
    by_contra fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  cases t with
  | none => rfl
  | some v => exact (D.sheets.valid j.1).exterior v he

end
end SFM.LiveProgress.Reset.Design
