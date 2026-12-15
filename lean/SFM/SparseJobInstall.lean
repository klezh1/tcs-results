module
public import SFM.SparseJob
public import SFM.SparseCanonInstall

/-!
# Building all local jobs before observing the input

The same list of atoms is used at every choice of shifts and strip
threshold. Each resulting job is backed by the concrete installation
theorem for its scene.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Parity
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α} {A : α → Finset V}

structure Reference (n : ℕ) (A : α → Finset V) (q : α → ℝ) (L : List α) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  all : ∀ i, i ∈ L
  nodup : L.Nodup
  size : L.length ≤ n
  sorted : L.Pairwise fun i j => q j ≤ q i

variable {σ : Type} [Fintype V]

theorem leader_injective (U : Slab.Layout V α σ) : Function.Injective U.leader := by
  intro i j he
  by_contra hn
  have hd := (Competitor.partition_of_perm U (.refl _)).separate i j hn
  exact disjoint_left.mp hd (U.inside i) (he ▸ U.inside j)

theorem reference (U : Slab.Layout V α σ) (hs : Fintype.card V ≤ n) :
    Reference n U.A U.q U.order := by
  refine ⟨(Competitor.partition_of_perm U (.refl _)).separate,?_,U.nodup,?_,U.sorted⟩
  · intro i
    rw [← List.mem_toFinset,U.all]
    exact mem_univ _
  · exact U.nodup.length_le_card.trans
      ((Fintype.card_le_of_injective _ (leader_injective U)).trans hs)

end
end SFM.Sparse

namespace SFM.Sparse.Board.Prepared
open Finset BaseField BaseField.Slots Parity
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [Nonempty Z] [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ}
  {q : α → ℝ} {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ}
  {L : List α} {A : α → Finset V}
  (B : Prepared s n m N a δ u R C D q y z)
  (H : Reference n A q L)
  (p : Fin 2) (w : Rows M) (j k : Fin m) (F G : Finset (Region R p w q))

def activeJob (b : Region R p w q) :
    Job Y Z s n R u C D q A (priorAtoms A R p w q) (selected R p w q L) := by
  let T := B.global A H.disjoint p w j k F G b
  let W := B.globalWitness A H.disjoint p w j k F G b
  have hs := B.global_segment A H.disjoint p w j k F G b H.nodup H.size
  have ho := B.global_ordered A H.disjoint p w j k F G b H.sorted
  have h := B.canonical_install H.all H.nodup H.sorted H.size p w j k F G A H.disjoint b
  refine ⟨T,W,h.choose,h.choose_spec.1,hs,ho,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro i hi
    rw [← sequence_map] at hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    rw [B.global_label]
    rfl
  · intro i hi l hl
    rw [← sequence_map] at hi hl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    rw [Scene.cost,B.global_label,B.global_label]
    rfl

def blankJob (he : ¬Nonempty (Region R p w q)) :
    Job Y Z s n R u C D q A (priorAtoms A R p w q) (selected R p w q L) := by
  let T := B.blank A H.disjoint
  let W := B.blankWitness A H.disjoint
  have hs : T.Segment (priorAtoms A R p w q) (selected R p w q L) := by
    rw [no_atoms he]
    exact B.blank_segment _ _ _
  have ho : T.Ordered (selected R p w q L) := by
    rw [no_atoms he]
    exact List.Pairwise.nil
  have h := Scene.install_window W (B.blank_stock _ _) hs ho
  refine ⟨T,W,h.choose,h.choose_spec,hs,ho,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    simp only [no_atoms he,List.not_mem_nil,false_implies,implies_true]

end
end SFM.Sparse.Board.Prepared
