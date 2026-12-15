module
public import SFM.SparseCanonProgram
public import SFM.RepairPortWire

/-!
# Invariance under changing the ambient contraction

A finite cast identifies the labels by their order in the row. The
cost comparison needs only the normalized local table and the phases
of the local pushed anchors.
-/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField Repair
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} {n N l l' : ℕ}
  {a b u h a' b' u' h' C : ℝ}
  {K : Canon s Y Z n N l a b u h C} {K' : Canon s Y Z n N l' a' b' u' h' C}

structure Same (K : Canon s Y Z n N l a b u h C) (K' : Canon s Y Z n N l' a' b' u' h' C)
    (hl : l = l') : Prop where
  origin : a = a'
  middle : b = b'
  pitch : u = u'
  height : h = h'
  q : ∀ i, K.q i = K'.q (Fin.cast hl i)
  main : ∀ t i, K.main t i = K'.main t (Fin.cast hl i)
  tie : ∀ t i, K.tie t i = K'.tie t (Fin.cast hl i)
  left : ∀ i, i ∈ K.F ↔ Fin.cast hl i ∈ K'.F
  right : ∀ i, i ∈ K.G ↔ Fin.cast hl i ∈ K'.G

namespace Same

variable {hl : l = l'} (H : K.Same K' hl)
include H

theorem data : HEq K K' := by
  obtain ⟨rfl,rfl,rfl,rfl,hq,hm,ht,hf,hg⟩ := H
  subst l'
  exact heq_of_eq (Canon.ext (funext hq) (funext fun t => funext (hm t))
    (funext fun t => funext (ht t)) (Finset.ext hf) (Finset.ext hg))

variable [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]

theorem acts : Port.castWord hl K.design.acts = K'.design.acts := by
  have e := H.data
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := H
  subst l'
  rw [eq_of_heq e]
  rfl

theorem costs {g : Finset (Fin l) → ℝ} {g' : Finset (Fin l') → ℝ}
    {t : Instruction (Fin l) (Fin l) → ℝ} {t' : Instruction (Fin l') (Fin l') → ℝ}
    (hg : HEq g g') (ht : HEq t t') :
    K.design.M g ∅ t = K'.design.M g' ∅ t' ∧ K.design.L g t = K'.design.L g' t' := by
  have e := H.data
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := H
  subst l'
  rw [eq_of_heq e,eq_of_heq hg,eq_of_heq ht]
  exact ⟨rfl,rfl⟩

end Same
end
end SFM.Sparse.Canon
