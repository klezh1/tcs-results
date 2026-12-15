module

public import SFM.BaseFieldCommon
public import SFM.SparseCanonMatch

/-!
# Invariance of the stored comparison list

The common data ignore the fresh shift, the fresh coordinate vector,
and the trial's two shores. Even the safety codes disappear from
the compatibility conditions since we install only fine common rows.
-/

@[expose] public section
namespace SFM.Sparse.Board
open Finset BaseField BaseField.Slots Parity Repair
open scoped Classical
noncomputable section

variable {α α' Y Z : Type} [Fintype α] [Fintype α'] {s : Budget.Scale}
  {m m' N : ℕ} {q : α → ℝ} {q' : α' → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {y' : Y → α' → ℝ} {z' : Z → α' → ℝ}
  {a a' δ u u' R R' : ℝ} {j k : Fin m} {j' k' : Fin m'}

namespace Prepared

variable {D : α → α → ℝ} {D' : α' → α' → ℝ} {n M : ℕ} {C : ℝ}
  {L : List α} {L' : List α'} {p p' : Fin 2} {w : Rows M}
  {B : Prepared s n m N a δ u R C D q y z}
  {B' : Prepared s n m' N a' δ u' R' C D' q' y' z'}
  {hall : ∀ i, i ∈ L} {hnd : L.Nodup} {hs : L.Pairwise fun i j => q j ≤ q i}
  {hl : L.length ≤ n} {F G : Finset (Region R p w q)}
  {hall' : ∀ i, i ∈ L'} {hnd' : L'.Nodup} {hs' : L'.Pairwise fun i j => q' j ≤ q' i}
  {hl' : L'.length ≤ n} {F' G' : Finset (Region R' p' w q')}
  {e : (selected R p w q L).length = (selected R' p' w q' L').length}


theorem common_same (ha : a = a') (hu : u = u') (hr : R = R')
    (hk : k.val = k'.val)
    (h : R ≤ s.n ^ ((-1:ℝ)/3)) (h' : R' ≤ s.n ^ ((-1:ℝ)/3))
    (rows : ∀ r : Fin (selected R p w q L).length,
      let i := Port.windowEquiv R (number p w) q L hall hnd r
      let i' := Port.windowEquiv R' (number p' w) q' L' hall' hnd' (Fin.cast e r)
      q i.val = q' i'.val ∧ ∀ t, z t i.val = z' t i'.val) :
    ((B.canon hall hnd hs hl p w j k F G).common
      (B.canon_stored hall hnd hs hl p w j k F G h)).Same
      ((B'.canon hall' hnd' hs' hl' p' w j' k' F' G').common
        (B'.canon_stored hall' hnd' hs' hl' p' w j' k' F' G' h')) e := by
  refine Canon.common_same _ _ _ _ e ha (by rw [ha,hu]) hu hr
    (fun r => (rows r).1) ?_ (fun t r => (rows r).2 t)
  rintro (t | t) r
  · let i := Port.windowEquiv R (number p w) q L hall hnd r
    let i' := Port.windowEquiv R' (number p' w) q' L' hall' hnd' (Fin.cast e r)
    change old s R a δ u k z t i.val = old s R' a' δ u' k' z' t i'.val
    rw [old,old,ite_eq_left h,ite_eq_left h',adjusted,adjusted]
    rw [first,first,ha,hu,hk,(rows r).2 t]
  · let i := Port.windowEquiv R (number p w) q L hall hnd r
    let i' := Port.windowEquiv R' (number p' w) q' L' hall' hnd' (Fin.cast e r)
    change names s R N a δ u q t i.val = names s R' N a' δ u' q' t i'.val
    rw [names_small h,names_small h',(rows r).1]

end Prepared
end
end SFM.Sparse.Board
