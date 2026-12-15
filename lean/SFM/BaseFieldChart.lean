module

public import SFM.BaseFieldMirrorBuilt
public import SFM.RepairPortWindow

/-!
# A canonical comparison choice on an ordinal interval

The input to the choice function contains no ambient atom or oracle.
Equality of charts therefore identifies the installed pilot list,
even when the two charts are used in different ambient layouts.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField Interleave PriceTransport PriceTransport.Pass BaseField.Slots
open scoped Classical
noncomputable section

structure Chart (Z : Type) [Fintype Z] where
  size : ℕ
  scene : Scene (Fin size) (Fin size) (Fin size) Z
  stock : scene.Stock
  segment : scene.Segment ∅ (List.finRange size)
  ordered : scene.Ordered (List.finRange size)

namespace Chart
variable {Z : Type} [Fintype Z] (C : Chart Z)

section
variable [Nonempty Z]

def choose : C.scene.Design (List.finRange C.size) :=
  Classical.choose (Scene.install_window C.scene.mainWitness C.stock C.segment C.ordered)

theorem built : C.choose.Built C.scene.mainWitness ∅ :=
  Classical.choose_spec (Scene.install_window C.scene.mainWitness C.stock C.segment C.ordered)

theorem acts_eq {D : Chart Z} (h : C = D) (he : C.size = D.size) :
    (he ▸ C.choose.acts) = D.choose.acts := by
  subst D
  rfl

end

theorem same {C D : Chart Z}
    (hs : C.size = D.size)
    (ha : C.scene.atom = atOne) (ha' : D.scene.atom = atOne)
    (hl : C.scene.label = id) (hl' : D.scene.label = id)
    (hq : ∀ i, C.scene.q i = D.scene.q (Fin.cast hs i))
    (hz : ∀ w i, C.scene.z w i = D.scene.z w (Fin.cast hs i))
    (hm : ∀ i j, C.scene.D i j = D.scene.D (Fin.cast hs i) (Fin.cast hs j))
    (hc : C.scene.C = D.scene.C)
    (hf : ∀ i, i ∈ C.scene.F ↔ Fin.cast hs i ∈ D.scene.F)
    (hg : ∀ i, i ∈ C.scene.G ↔ Fin.cast hs i ∈ D.scene.G)
    (hn : C.scene.N = D.scene.N) (ho : C.scene.a = D.scene.a)
    (hb : C.scene.b = D.scene.b) (hu : C.scene.u = D.scene.u) (hh : C.scene.h = D.scene.h)
    (ht : C.scene.n = D.scene.n) (hd : C.scene.depth = D.scene.depth)
    (hδ : C.scene.d = D.scene.d) : C = D := by
  cases C with
  | mk k R =>
    cases D with
    | mk m S =>
      change k = m at hs
      subst m
      have he : R = S := by
        have hq' : R.q = S.q := funext hq
        have hz' : R.z = S.z := funext (fun w => funext (hz w))
        have hm' : R.D = S.D := funext (fun i => funext (hm i))
        have hf' : R.F = S.F := Finset.ext hf
        have hg' : R.G = S.G := Finset.ext hg
        clear hq hz hm hf hg
        cases R
        cases S
        simp only at ha ha' hl hl' hc hn ho hb hu hh ht hd hδ hq' hz' hm' hf' hg'
        subst_vars
        rfl
      subst S
      rfl

end Chart
end
end SFM.Repair.Port
