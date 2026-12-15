module
public import SFM.SparseSceneVolume
public import SFM.SparseWindowSplit
public import SFM.BaseFieldLift

/-!
# A common physical atom type for all nonempty windows

Every local label projects to a unique global atom. Extending the
label map arbitrarily elsewhere permits instructions at all windows
to have the same type. No score or measured table depends on this
extension.
-/

@[expose] public section
namespace SFM.Sparse.Board.Prepared
open Finset BaseField BaseField.Slots Parity
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}
  (B : Prepared s n m N a δ u R C D q y z)
  (A : α → Finset V) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
  (p : Fin 2) (w : Rows M) (j k : Fin m) (F G : Finset (Region R p w q))
  (b : Region R p w q)

def global : Scene V α (Region R p w q) (Fields α Y Z) :=
  (B.scene A hA p w j k F G).lift (labels R p w q) A hA b

def globalWitness : (B.global A hA p w j k F G b).Witness Z :=
  Scene.lift_witness (B.witness A hA p w j k F G) (labels R p w q) A hA b

theorem global_label (x : Region R p w q) :
    (B.global A hA p w j k F G b).label (labels R p w q x) = x :=
  Scene.lift_label _ _ _ _ _ x

theorem global_segment (hn : L.Nodup) (hl : L.length ≤ n) :
    (B.global A hA p w j k F G b).Segment (priorAtoms A R p w q) (selected R p w q L) := by
  rw [← sequence_map]
  exact Scene.lift_segment _ _ _ _ _ (fun _ => rfl) (B.segment A hA p w j k F G hn hl)

theorem global_ordered (hs : L.Pairwise fun i j => q j ≤ q i) :
    (B.global A hA p w j k F G b).Ordered (selected R p w q L) := by
  rw [← sequence_map]
  exact Scene.lift_ordered _ _ _ _ _ (B.ordered A hA p w j k F G hs)

theorem global_stock (h : ∀ x, x ∈ L) (hn : L.Nodup) (hl : L.length ≤ n) :
    (B.global A hA p w j k F G b).Stock :=
  (B.global_segment A hA p w j k F G b hn hl).stock (fun x =>
    ⟨_,(sequence_map R p w q L) ▸ List.mem_map.mpr ⟨x,sequence_all h x,rfl⟩,
      B.global_label A hA p w j k F G b x⟩)

theorem global_slot {x : α} (hx : x ∈ selected R p w q L) :
    (B.global A hA p w j k F G b).tileKey x =
      signature N (midpoint a δ u) u q (fields s R N a δ u j k q y z) x := by
  rw [← sequence_map] at hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  rw [Scene.tileKey,Function.comp_apply,B.global_label]
  exact signature_pullback N (midpoint a δ u) u q (fields s R N a δ u j k q y z)
    (labels R p w q) i

theorem global_cost (f : Finset V → ℝ) (L : List α) :
    let T := B.global A hA p w j k F G b
    let W := B.globalWitness A hA p w j k F G b
    let T' := B.scene A hA p w j k F G
    let W' := B.witness A hA p w j k F G
    let pre := priorAtoms A R p w q
    let l := selected R p w q L
    let l' := Parity.sequence R p w q L
    W.J f pre l + T.residual f pre l + T.h * Folds.gap (T.localTable f pre l) T.F T.G =
      W'.J f pre l' + T'.residual f pre l' + T'.h * Folds.gap (T'.localTable f pre l') F G := by
  dsimp only [globalWitness,global]
  let T := B.scene A hA p w j k F G
  have he : ∀ i, A (labels R p w q i) = T.atom i := fun _ => rfl
  rw [← sequence_map,T.lift_J _ _ hA b he,T.lift_residual _ _ hA b he,
    T.lift_table _ _ hA b he]
  rfl

end
end SFM.Sparse.Board.Prepared
