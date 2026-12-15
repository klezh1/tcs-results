module
public import SFM.SparseCutsZero
public import SFM.SparseCutsTies
public import SFM.InternalPricePatchPool

/-! # Actual ordinal anchors and the exceptional set of a live sparse trial -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InternalPrice
open FiniteMenu FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n)
  (x : R.Samples P Y) (old : R.Phases)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
  (a z : Fin (repeats n))

def rowMarks : R.Marks P := fun j i w a z =>
  (Y j).marked i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    (x j i w a).1 (x j i w a).2 (old j i w z)

variable (hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3))

abbrev commonRow (hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3)) :=
  (Y j).baseRow i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    (x j i w a).1 (x j i w a).2 (old j i w z) hr

def commonActs (hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3)) :=
  if h : Nonempty (Region (R.height j i) i.2 w P.layout.q) then
    (R.commonRow P Y S hc hs x old j i w a z hr).design.acts.map
      (fun I => ((R.rowPort P hs j i w (Classical.choice h)).push I).anchor)
  else []

theorem commonActs_eq (v : Region (R.height j i) i.2 w P.layout.q) :
    R.commonActs P Y S hc hs x old j i w a z hr =
      (R.commonRow P Y S hc hs x old j i w a z hr).design.acts.map
        (fun I => ((R.rowPort P hs j i w v).push I).anchor) := by
  rw [commonActs,dite_eq_left (show Nonempty (Region (R.height j i) i.2 w P.layout.q) from ⟨v⟩)]
  rfl

theorem clean_row (l : List (Fin (R.rowLabels P j i w).length))
    (hL : ∃ u v, List.finRange (R.rowLabels P j i w).length = u ++ l ++ v)
    (hz : ∀ t ∈ l, t ∉ R.rowMarks P Y S hc hs x old j i w a z) :
    (R.rowCanon P Y S hc hs x old j i w a z).Common
      (R.commonRow P Y S hc hs x old j i w a z hr) l :=
  (Y j).clean_common i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    (x j i w a).1 (x j i w a).2 (old j i w z) (R.fresh_zero P j) hr l hL hz

theorem ordered_row (h : ¬ R.height j i ≤ s.n ^ ((-1:ℝ)/3))
    (l : List (Fin (R.rowLabels P j i w).length))
    (hL : ∃ u v, List.finRange (R.rowLabels P j i w).length = u ++ l ++ v)
    (hz : ∀ t ∈ l, t ∉ R.rowMarks P Y S hc hs x old j i w a z) :
    let K := R.rowCanon P Y S hc hs x old j i w a z
    l.Pairwise (fun r t => K.scene.key t ≤ K.scene.key r) := by
  intro K
  obtain ⟨u,v,he⟩ := hL
  have ho := K.order
  have hm : l.Pairwise fun r t => K.q t ≤ K.q r := by
    change (List.finRange (R.rowLabels P j i w).length).Pairwise _ at ho
    rw [he] at ho
    exact (List.pairwise_append.mp (List.pairwise_append.mp ho).1).2.1
  exact (Y j).row_order i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    (x j i w a).1 (x j i w a).2 (old j i w z) (R.fresh_zero P j)
    (fun t ht h' => hz t ht (mem_union_left _ h')) h hm

end
end SFM.LiveProgress.Reset.Design
