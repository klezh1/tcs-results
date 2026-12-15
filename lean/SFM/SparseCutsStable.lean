module
public import SFM.SparseCutsZero
public import SFM.CenterUpdateCommonStrip

/-!
# The common row does not depend on any current sparse field

The stored phase is the only trial-dependent datum. The current
ticket, the fresh phase, and even the active support may all change.
-/

@[expose] public section
namespace SFM.Sparse.Board.Prepared
open Finset BaseField BaseField.Slots Parity Repair
noncomputable section

variable {α α' Y Z : Type} [Fintype α] [Fintype α'] {s : Budget.Scale}
  {m m' N : ℕ} {q : α → ℝ} {q' : α' → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {y' : Y → α' → ℝ} {z' : Z → α' → ℝ}
  {a a' δ u u' R R' : ℝ} {j k : Fin m} {j' k' : Fin m'}
  {D : α → α → ℝ} {D' : α' → α' → ℝ} {n M : ℕ} {C : ℝ}
  {L : List α} {L' : List α'} {p p' : Fin 2} {w : Rows M}
  {B : Prepared s n m N a δ u R C D q y z}
  {B' : Prepared s n m' N a' δ u' R' C D' q' y' z'}
  {hall : ∀ i, i ∈ L} {hnd : L.Nodup} {hs : L.Pairwise fun i j => q j ≤ q i}
  {hl : L.length ≤ n} {F G : Finset (Region R p w q)}
  {hall' : ∀ i, i ∈ L'} {hnd' : L'.Nodup} {hs' : L'.Pairwise fun i j => q' j ≤ q' i}
  {hl' : L'.length ≤ n} {F' G' : Finset (Region R' p' w q')}
  {e : (selected R p w q L).length = (selected R' p' w q' L').length}

theorem stored_match (ha : a = a') (hu : u = u') (hr : R = R')
    (hsmall : R ≤ s.n ^ ((-1:ℝ)/3)) (hsmall' : R' ≤ s.n ^ ((-1:ℝ)/3))
    (hk : k.val = k'.val)
    (rows : ∀ r : Fin (selected R p w q L).length,
      let i := (selected R p w q L).get r
      let i' := (selected R' p' w q' L').get (Fin.cast e r)
      q i = q' i' ∧ (∀ t, z t i = z' t i')) :
    ((B.canon hall hnd hs hl p w j k F G).common
      (B.canon_stored hall hnd hs hl p w j k F G hsmall)).Same
      ((B'.canon hall' hnd' hs' hl' p' w j' k' F' G').common
        (B'.canon_stored hall' hnd' hs' hl' p' w j' k' F' G' hsmall')) e := by
  refine Canon.common_same _ _ _ _ e ha (by rw [ha,hu]) hu hr (fun r => (rows r).1)
    ?_ (fun t r => (rows r).2 t)
  rintro (t|t) r
  · let i := (selected R p w q L).get r
    let i' := (selected R' p' w q' L').get (Fin.cast e r)
    change old s R a δ u k z t i = old s R' a' δ u' k' z' t i'
    have hh : z t i = z' t i' := (rows r).2 t
    rw [old,old,ite_eq_left hsmall,ite_eq_left hsmall']
    simp only [adjusted,hh,first,hk,ha,hu]
  · change names s R N a δ u q t ((selected R p w q L).get r) =
      names s R' N a' δ u' q' t ((selected R' p' w q' L').get (Fin.cast e r))
    rw [names_small hsmall,names_small hsmall',(rows r).1]

end
end SFM.Sparse.Board.Prepared
