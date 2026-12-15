module

public import SFM.BaseFieldExterior
public import SFM.BaseFieldExteriorEnergy

/-!
# Exact reuse of comparison words at unaffected tree nodes

For fine windows the two local optimization predicates agree for
every proposed list, even on an arbitrary submodular table. For
coarse windows the empty list already implements the identity.
-/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Slots BaseField.Scene Repair
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z]
    {n N l : ℕ} {a b u h C : ℝ} {K K' : Canon s Y Z n N l a b u h C}
    {L M : List (Fin l)}

namespace Common
variable (e : K.Common K' L)
include e

theorem ready (t : List (Instruction (Fin l) (Fin l))) :
    K.scene.Ready t ↔ K'.scene.Ready t := by
  have hD : K.scene.cost = K'.scene.cost := e.fine.agree e.fine' e.tie
  rw [Ready,Ready,hD]
  rfl

theorem score (f : Finset (Fin l) → ℝ) (P : Finset (Fin l)) (Q : List (Fin l)) :
    K.scene.score f P Q = K'.scene.score f P Q := by
  change priceScan Port.atOne id f P K.q Q = priceScan Port.atOne id f P K'.q Q
  rw [e.q]

theorem width (f : Finset (Fin l) → ℝ) (P : Finset (Fin l)) (Q : List (Fin l)) :
    K.witness.J f P Q = K'.witness.J f P Q := by
  have hq : K.scene.q = K'.scene.q := e.q
  have hz : K.witness.z = K'.witness.z := e.tie
  rw [Witness.J,Witness.J,hq,hz]
  rfl

theorem residual (f : Finset (Fin l) → ℝ) (P : Finset (Fin l)) :
    K.scene.residual f P L = K'.scene.residual f P L :=
  e.masks.energy Port.atOne f P h

theorem drop (g : K.Common K' M) (f : Finset (Fin l) → ℝ) (P : Finset (Fin l)) :
    K.scene.Drop f P L M ↔ K'.scene.Drop f P L M := by
  rw [Drop,Drop,e.score f P L,e.score f P M,e.residual f P,g.residual f P]

theorem tieAt_eq (P : Finset (Fin l)) :
    tieAt K.witness P L = tieAt K'.witness P L := by
  have hu := e.subset (K'.scene.sorted_perm L).symm.subset
  apply congrArg shortest
  funext t
  apply propext
  simp only [TieWord,e.sorted,e.ready,e.drop hu,e.width]
  rfl

end Common

theorem Common.merge (e : K.Common K' (L ++ M)) (P : Finset (Fin l)) :
    K.scene.mergeAt P L M = K'.scene.mergeAt P L M := by
  have el : K.Common K' L := e.subset (List.subset_append_left _ _)
  have er : K.Common K' M := e.subset (List.subset_append_right _ _)
  have et := e.subset (K'.scene.sorted_perm (L ++ M)).symm.subset
  have es := e.subset ((K'.scene.sorted_perm L).append (K'.scene.sorted_perm M)).symm.subset
  apply congrArg shortest
  funext t
  apply propext
  simp only [Comparison,el.sorted,er.sorted,e.sorted,e.ready,es.drop et,es.residual]
  rfl

theorem Exterior.merge (e : K.Exterior K' (L ++ M)) (P : Finset (Fin l)) :
    K.scene.mergeAt P L M = K'.scene.mergeAt P L M := by
  rcases e with e | ⟨g,g'⟩
  · exact e.merge P
  have hs {R : Canon s Y Z n N l a b u h C}
      (hg : (L ++ M).Pairwise fun i j => R.scene.key j ≤ R.scene.key i) :
      R.scene.mergeAt P L M = [] := by
    apply mergeAt_idle
    obtain ⟨hl,hr,_⟩ := List.pairwise_append.mp hg
    rw [ordered_self hl,ordered_self hr,ordered_self hg]
  rw [hs g,hs g']

theorem Exterior.tie [Nonempty Z] (e : K.Exterior K' L) {P : Finset (Fin l)}
    (hs : K.scene.Segment P L) (ho : K.scene.Ordered L)
    (hs' : K'.scene.Segment P L) (ho' : K'.scene.Ordered L) :
    tieAt K.witness P L = tieAt K'.witness P L := by
  rcases e with e | ⟨g,g'⟩
  · exact e.tieAt_eq P
  rw [tieAt_idle _ hs ho (ordered_self g),tieAt_idle _ hs' ho' (ordered_self g')]

end
end SFM.Sparse.Canon
