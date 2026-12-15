module
public import SFM.SparseSelected
public import SFM.SparseCanonOffset

/-!
# Comparing physical and local programs at a ticket
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board Repair
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (x : P.Ticket i w) (j k : Fin m)

def ordinal := B.canon H.all H.nodup H.sorted H.size i.2 w j k
  (P.negativeMask i w x) (P.positiveMask i w x)

theorem program_empty (he : ¬ Nonempty (Region (R i.1) i.2 w q)) :
    (P.program i w B H x j k).T.acts = [] := by
  apply (P.program i w B H x j k).built.empty
  simp [Scene.positions,Runs.occupied,Prepared.no_atoms he]

variable (v : Region (R i.1) i.2 w q)

theorem ordinal_acts :
    let W := Port.window A (R i.1) (number i.2 w) q L H.all H.nodup v
    (P.program i w B H x j k).T.acts =
      (P.ordinal i w B H x j k).design.acts.map (fun I => (W.push I).anchor) := by
  rw [program,dite_eq_left (show Nonempty (Region (R i.1) i.2 w q) from ⟨v⟩)]
  exact (B.canonical_install H.all H.nodup H.sorted H.size i.2 w j k
    (P.negativeMask i w x) (P.positiveMask i w x) A H.disjoint (Classical.choice
      (show Nonempty (Region (R i.1) i.2 w q) from ⟨v⟩))).choose_spec.2.1

theorem ordinal_score (d : ℕ) (t : Instruction V ι → ℝ) (f : Finset V → ℝ) :
    let W := Port.window A (R i.1) (number i.2 w) q L H.all H.nodup v
    let T := (P.ordinal i w B H x j k).design
    let g := fun X => f (W.side X) - f (W.side ∅)
    let r := BaseField.stored t ∘ W.push
    P.score i w B H d t f (x,j) k = T.M g ∅ r + T.L g r / (d:ℝ)^2 := by
  intro W T g r
  have hm : T.M g ∅ r = T.M (f ∘ W.side) ∅ r :=
    subtract_M (f ∘ W.side) (f (W.side ∅)) T ∅ r
  have hl : T.L g r = T.L (f ∘ W.side) r :=
    subtract_L (f ∘ W.side) (f (W.side ∅)) T r
  rw [hm,hl]
  unfold score
  dsimp only
  rw [program,dite_eq_left (show Nonempty (Region (R i.1) i.2 w q) from ⟨v⟩)]
  have hh := (B.canonical_install H.all H.nodup H.sorted H.size i.2 w j k
    (P.negativeMask i w x) (P.positiveMask i w x) A H.disjoint (Classical.choice
      (show Nonempty (Region (R i.1) i.2 w q) from ⟨v⟩))).choose_spec.2.2 f t
  exact congrArg₂ (· + ·) hh.1 (congrArg (· / (d:ℝ)^2) hh.2)

end
end SFM.Sparse.Parity.Plan
