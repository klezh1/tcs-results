module
public import SFM.SparseCanonSame

/-!
# From agreement on raw fields to agreement on the ordinal design

At fine scales guard masks use a fixed shift of the center. At coarse
scales the guard comparison also checks the chosen alphabet coding.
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

theorem fields_eq (N : ℕ) (ha : a = a') (hu : u = u') (hr : R = R')
    (hj : j.val = j'.val) (hk : k.val = k'.val)
    {i : α} {i' : α'} (hg : ∀ t : Option Y, names s R N a δ u q t i = names s R' N a' δ u' q' t i')
    (hy : ∀ t, y t i = y' t i') (hz : ∀ t, z t i = z' t i') (t : Y ⊕ Z ⊕ Option Y) :
    fields s R N a δ u j k q y z t i = fields s R' N a' δ u' j' k' q' y' z' t i' := by
  subst a' u' R'
  rcases t with t|t|t
  · simp only [fields,Sum.elim_inl,adjusted,hy,first,hj]
  · by_cases hr : R ≤ s.n ^ ((-1:ℝ)/3)
    · simp only [fields,Sum.elim_inr,Sum.elim_inl,old,hr,ite_true,adjusted,hz,first,hk]
    · simp only [fields,Sum.elim_inr,Sum.elim_inl,old,hr,ite_false,Pi.zero_apply]
  · exact hg t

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

theorem canon_same (ha : a = a') (hu : u = u') (hr : R = R')
    (hj : j.val = j'.val) (hk : k.val = k'.val)
    (rows : ∀ r : Fin (selected R p w q L).length,
      let i := Port.windowEquiv R (number p w) q L hall hnd r
      let i' := Port.windowEquiv R' (number p' w) q' L' hall' hnd' (Fin.cast e r)
      q i.val = q' i'.val ∧ (∀ t, y t i.val = y' t i'.val) ∧
        (∀ t, z t i.val = z' t i'.val) ∧ (i ∈ F ↔ i' ∈ F') ∧ (i ∈ G ↔ i' ∈ G'))
    (guard : ∀ r : Fin (selected R p w q L).length, ∀ t : Option Y,
      names s R N a δ u q t (Port.windowEquiv R (number p w) q L hall hnd r).val =
      names s R' N a' δ u' q' t (Port.windowEquiv R' (number p' w) q' L' hall' hnd' (Fin.cast e r)).val) :
    (B.canon hall hnd hs hl p w j k F G).Same
      (B'.canon hall' hnd' hs' hl' p' w j' k' F' G') e := by
  refine ⟨ha,by rw [ha,hu],hu,hr,fun r => (rows r).1,?_,fun t r => (rows r).2.2.1 t,?_,?_⟩
  · intro t r
    exact fields_eq N ha hu hr hj hk (guard r) (rows r).2.1 (rows r).2.2.1 t
  · intro r
    simp only [canon,mem_filter,mem_univ,true_and]
    exact (rows r).2.2.2.1
  · intro r
    simp only [canon,mem_filter,mem_univ,true_and]
    exact (rows r).2.2.2.2

end Prepared
end
end SFM.Sparse.Board
