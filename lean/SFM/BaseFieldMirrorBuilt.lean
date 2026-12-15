module

public import SFM.BaseFieldMirrorCuts

/-!
# Reuse of the full comparison design

The billing inequalities are identities under prefix expansion. Both
the label geometry and the auxiliary witness may be reindexed, and all
execution bounds hold at the actual oracle table.
-/

@[expose] public section
namespace SFM.Repair.Port.Mirror
open Finset BaseField Interleave PriceTransport PriceTransport.Pass BaseField.Slots
open scoped Classical
noncomputable section
variable {B α ι δ γ Z : Type} [DecidableEq B] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [Fintype γ] [DecidableEq γ] [Fintype Z]
    {L : Port B α ι} {R : Scene B B δ Z} {S : Scene α ι γ Z}
    (M : Mirror L R S)

include M
variable {l : List B} {Z' : Type} [Fintype Z']
    {W : R.Witness Z'} {W' : S.Witness Z'} (T : R.Design l)

theorem total (m : ℕ) : R.totalCalls m = S.totalCalls m := by
  simp only [Scene.totalCalls,Scene.callsAt,M.keys]

theorem tie (hC : W.C = W'.C) : Scene.tieCoefficient W = Scene.tieCoefficient W' := by
  rw [Scene.tieCoefficient,Scene.tieCoefficient,M.K,Scene.Witness.tieRate,
    Scene.Witness.tieRate,hC]

theorem costAt (m : ℕ) : R.costAt m = S.costAt m := by
  simp only [Scene.costAt,M.keys,Scene.coefficient,M.K,M.C]

theorem collection : R.collectionFactor = S.collectionFactor := by
  simp only [Scene.collectionFactor,M.K,M.C]

theorem installed (ha : R.Ready T.acts) : S.Ready (M.extend T).acts := by
  rw [M.acts]
  simpa only [List.map_map,Function.comp_def] using (M.ready ha).anchors

theorem built (ht : T.Built W ∅) (hC : W.C = W'.C) (hz : ∀ t i, W.z t i = W'.z t (M.e i)) :
    (M.extend T).Built W' L.pre := by
  refine ⟨M.installed T ht.ready,?_,?_,M.executable T ht.executable,?_,?_,?_,?_⟩
  · rw [M.acts,List.length_map,← M.positions,← M.total]
    exact ht.length
  · intro he
    rw [M.acts,ht.empty ((M.positions l).trans he),List.map_nil]
  · intro f hf
    have h := ht.drop _ (M.submodular hf)
    rw [Scene.Drop,M.score,M.score,M.residual,M.residual,M.sorted] at h
    exact h
  · intro f hf
    have h := ht.sort _ (M.submodular hf)
    rw [M.atom,← L.bill,M.tie hC,M.J f l hz,M.costAt,M.positions,M.residual] at h
    rw [M.target]
    exact h
  · intro f hf
    have h := ht.collect _ (M.submodular hf)
    rw [M.atom,← L.bill,M.collection,M.residual] at h
    rw [M.target]
    exact h
  · intro f hf
    have h := ht.cross _ (M.submodular hf)
    rw [M.atom,← L.bill,M.keys,M.collection,M.residual,M.h,M.gap] at h
    rw [M.target]
    exact h

theorem built_main (ht : T.Built R.mainWitness ∅) : (M.extend T).Built S.mainWitness L.pre :=
  M.built T ht M.C M.z

end
end SFM.Repair.Port.Mirror
