module
public import SFM.SparseSceneMasks

/-!
# Empty enlargements

A uniform family of clocks includes rows that contain no atoms.
A one-point label space makes these rows type-correct. Their
reference lists, execution tapes and both sets of groups are empty.
-/

@[expose] public section
namespace SFM.Sparse.Board.Prepared
open Finset BaseField BaseField.Slots Parity
noncomputable section

variable {α Y Z V : Type} [Fintype α] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ}
  (B : Prepared s n m N a δ u R C D q y z)
  (A : α → Finset V) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))

def blank : Scene V α Unit (Fields α Y Z) where
  atom := A
  disjoint := hA
  label := fun _ => ()
  q := 0
  z := 0
  D := 0
  metric := ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => by simp⟩
  C := C
  one := B.payment.one
  separates _ _ := ⟨.inr (.inr none),by simp⟩
  lip _ _ := by simp
  F := ∅
  G := ∅
  N := N
  a := a
  b := midpoint a δ u
  u := u
  h := R
  tracks := by
    refine ⟨B.setup.fresh.positive,B.setup.fresh.mid_range.1,B.setup.fresh.mid_range.2,?_⟩
    rintro _ ⟨_,e⟩
    cases e <;> simp only [score,Bool.false_eq_true,ite_false,ite_true,
      Pi.zero_apply,add_zero,sub_zero] <;>
      constructor <;> linarith only [B.setup.guard.left,B.setup.guard.right,B.setup.fresh.positive]
  pitch := B.pitch
  span _ _ := by simp only [Pi.zero_apply,sub_zero]
                 exact mul_nonneg zero_le_two (B.setup.fresh.positive.le.trans B.pitch)
  n := n
  size := lt_of_lt_of_le (by decide) (SceneScale.large B.payment.size)
  depth := SceneScale.depth n
  levels := SceneScale.depth_pos B.payment.size
  depth_le := SceneScale.depth_upper B.payment.size
  d := SceneScale.floor s
  floor := s.positive _
  lower := SceneScale.lower B.payment.size
  upper := SceneScale.upper B.payment.size B.payment.small B.setup.fresh.positive.le
    (B.pitch.trans B.height)
  aspect _ _ := SceneScale.aspect B.payment.size B.payment.small B.setup.fresh.positive.le
    (B.pitch.trans B.height) zero_le_one
  tie_aspect _ _ := SceneScale.tie B.payment.size zero_le_one

def blankWitness : (B.blank A hA).Witness Z where
  z := 0
  C := C
  one := B.payment.one
  separates _ _ := ⟨Classical.arbitrary Z,by change (0:ℝ) ≤ _; simp⟩

omit [Nonempty Z] in
theorem blank_stock : (B.blank A hA).Stock := by
  refine ⟨?_,fun i j h => (h (Subsingleton.elim _ _)).elim⟩
  rw [Fintype.card_unit]
  exact (B.blank A hA).size

omit [Nonempty Z] in
theorem blank_segment (pre : Finset V) : (B.blank A hA).Segment pre [] :=
  ⟨List.nodup_nil,by simp [Interleave.cover],Nat.zero_le _,by simp⟩

omit [Nonempty Z] [Fintype α] in
theorem no_atoms {p : Fin 2} {w : Rows M} (hempty : ¬Nonempty (Region R p w q))
    (L : List α) : selected R p w q L = [] := by
  rw [← sequence_map]
  have hz : Parity.sequence R p w q L = [] := by
    by_contra hn
    obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ hn
    exact hempty ⟨x⟩
  rw [hz,List.map_nil]

end
end SFM.Sparse.Board.Prepared
