module
public import SFM.SparseSceneLift

/-!
# Lifting the ordered mask bands to their global labels

The first band is physically charged in the prefix. The second and
third bands are precisely the two exclusive lists used in the
pressure experiment, including the case of an empty list.
-/

@[expose] public section
namespace SFM.Sparse.Board.Prepared
open Finset BaseField BaseField.Slots Parity Interleave
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}
  (B : Prepared s n m N a δ u R C D q y z)
  (A : α → Finset V) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
  (p : Fin 2) (w : Rows M) (j k : Fin m) (F G : Finset (Region R p w q))
  (b : Region R p w q)

theorem global_project (h : ∀ i, i ∈ L) (S : Finset (Region R p w q)) (x : α) :
    x ∈ selected R p w q L ∧ (B.global A hA p w j k F G b).label x ∈ S ↔
      x ∈ S.map (labels R p w q) := by
  rw [← sequence_map,List.mem_map,mem_map]
  constructor
  · rintro ⟨⟨i,_,rfl⟩,hi⟩
    rw [B.global_label] at hi
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    rw [B.global_label]
    exact ⟨⟨i,sequence_all h i,rfl⟩,hi⟩

theorem band_set (h : ∀ i, i ∈ L) :
    let T := B.global A hA p w j k F G b
    let l := selected R p w q L
    let e := labels R p w q
    (T.band l 2).toFinset = (F \ G).map e ∧
    (T.band l 1).toFinset = (G \ F).map e ∧
    (T.band l 3).toFinset = (F ∩ G).map e := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · ext x
    rw [List.mem_toFinset,Scene.band_left]
    exact B.global_project A hA p w j k F G b h _ _
  · ext x
    rw [List.mem_toFinset,Scene.band_right]
    exact B.global_project A hA p w j k F G b h _ _
  · ext x
    rw [List.mem_toFinset,Scene.band_both]
    exact B.global_project A hA p w j k F G b h _ _

theorem physical_start (h : ∀ i, i ∈ L) :
    let T := B.global A hA p w j k F G b
    let l := selected R p w q L
    Scene.Bands.start T l (priorAtoms A R p w q) =
      (before R p w q ∪ (F ∩ G).map (labels R p w q)).biUnion A := by
  dsimp only [Scene.Bands.start,priorAtoms]
  rw [cover_set,(B.band_set A hA p w j k F G b h).2.2,union_biUnion]
  rfl

end
end SFM.Sparse.Board.Prepared
