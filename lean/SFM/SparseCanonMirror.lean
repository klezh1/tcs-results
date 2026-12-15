module
public import SFM.SparseCanonRow

/-!
# Embedding the ordinal design into a live row
-/

@[expose] public section
namespace SFM.Sparse.Board.Prepared
open Finset BaseField BaseField.Slots Parity Repair
open scoped Classical
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}
  (B : Prepared s n m N a δ u R C D q y z)
  (hall : ∀ i, i ∈ L) (hnd : L.Nodup) (hs : L.Pairwise fun i j => q j ≤ q i)
  (hl : L.length ≤ n) (p : Fin 2) (w : Rows M) (j k : Fin m)
  (F G : Finset (Region R p w q))
  (A : α → Finset V) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
  (b : Region R p w q)

def mirror :
    (Port.window A R (number p w) q L hall hnd b).Mirror
      (B.canon hall hnd hs hl p w j k F G).scene (B.global A hA p w j k F G b) where
  e := Port.windowEquiv R (number p w) q L hall hnd
  atom := rfl
  target := rfl
  free := Port.window_free A R (number p w) q L hall hnd b hA
  label i := (B.global_label A hA p w j k F G b
    (Port.windowEquiv R (number p w) q L hall hnd i)).symm
  distance i t := by
    let e := Port.windowEquiv R (number p w) q L hall hnd
    change (B.global A hA p w j k F G b).cost (labels R p w q (e i))
      (labels R p w q (e t)) ≤ (B.canon hall hnd hs hl p w j k F G).D i t
    rw [Scene.cost,B.global_label,B.global_label]
    exact B.canon_dominates hall hnd hs hl p w j k F G i t
  q _ := rfl
  z _ _ := rfl
  left i := (mem_filter.trans (and_iff_right (mem_univ i)))
  right i := (mem_filter.trans (and_iff_right (mem_univ i)))
  C := rfl
  N := rfl
  b := rfl
  u := rfl
  h := rfl
  n := rfl
  d := rfl
  depth := rfl

end
end SFM.Sparse.Board.Prepared
