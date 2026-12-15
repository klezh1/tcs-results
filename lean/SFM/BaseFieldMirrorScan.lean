module

public import SFM.BaseFieldMirror
public import SFM.RepairPortLaw
public import SFM.CompetitorAssembly

/-!
# Exact transfer of scores, tables and measured gaps

All identities hold for every ambient table. Submodularity is used
only when applying the local performance theorem.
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

theorem disjoint : ∀ i j, i ≠ j → Disjoint (L.atom i) (L.atom j) := by
  rw [← M.target]
  exact S.disjoint

theorem submodular {f : Finset α → ℝ} (hf : IsSubmodular f) : IsSubmodular (f ∘ L.side) := by
  let g := fun A => f (L.pre ∪ A)
  have hg : IsSubmodular g := by
    intro X Y
    have hx : L.pre ∪ (X ∪ Y) = (L.pre ∪ X) ∪ (L.pre ∪ Y) := by
      ext x; simp only [mem_union]; tauto
    unfold g
    rw [hx,union_inter_distrib_left]
    exact hf _ _
  exact Competitor.table_submodular (L.atom ∘ L.e) hg
    (fun i j h => M.disjoint _ _ (L.e.injective.ne h))

theorem ready {a : List (Instruction B B)} (h : R.Ready a) : S.Ready (a.map L.push) :=
  L.ready M.disjoint M.free M.atom M.target M.distance M.d.symm M.K.symm M.n.symm h

variable (f : Finset α → ℝ) (l : List B)

theorem score : R.score (f ∘ L.side) ∅ l = S.score f L.pre (l.map L.e) := by
  have hs := L.scan_map (Interleave.price L.atom f (S.q ∘ S.label)) ∅ l
  rw [side_empty] at hs
  rw [Scene.score, Scene.score,priceScan,priceScan,M.atom,M.target,hs]
  apply congrArg (fun t => scan atOne t ∅ l)
  funext P i
  simp only [Interleave.price,Function.comp_apply,side_union,atOne,block_one,M.q,M.label]

theorem loss : R.loss (f ∘ L.side) ∅ l = S.loss f L.pre (l.map L.e) := by
  rw [Scene.loss,Scene.loss,M.score,M.score,M.sorted]

theorem table {U : Finset δ} {V : Finset γ} (he : ∀ i, i ∈ U ↔ M.e i ∈ V) :
    R.localTable (f ∘ L.side) ∅ l U = S.localTable f L.pre (l.map L.e) V := by
  have h (i : B) : decide (S.label (L.e i) ∈ V) = decide (R.label i ∈ U) := by
    simp only [he,M.label]
  rw [Scene.localTable,Scene.localTable,quotient,quotient,M.atom,M.target]
  change f (L.side (∅ ∪ PriceTransport.expand atOne l R.label U)) - f (L.side ∅) = _
  rw [PriceTransport.expand,PriceTransport.expand,L.filter_map l h,L.side_cover,side_empty]

theorem gap : R.gap (f ∘ L.side) ∅ l = S.gap f L.pre (l.map L.e) := by
  rw [Scene.gap,Scene.gap,Folds.gap,Folds.gap,M.table f l M.left,M.table f l M.right,
    M.table f l (U := R.F ∩ R.G) (V := S.F ∩ S.G) (by simp [M.left,M.right]),
    M.table f l (U := R.F ∪ R.G) (V := S.F ∪ S.G) (by simp [M.left,M.right])]

theorem local_price {U : Finset δ} {V : Finset γ} (he : ∀ i, i ∈ U ↔ M.e i ∈ V) :
    scanResidual R.atom R.label (f ∘ L.side) ∅ l U =
      scanResidual S.atom S.label f L.pre (l.map L.e) V := by
  let q : γ → ℝ := fun i => if i ∈ V then 1 else 0
  have hs := L.scan_map (Interleave.price L.atom f (q ∘ S.label)) ∅ l
  rw [side_empty] at hs
  have hu := M.table f l he
  unfold Scene.localTable at hu
  rw [scanResidual,scanResidual,Widths.residual,Widths.residual,hu,scan_sum,scan_sum]
  apply congrArg (fun z => quotient S.atom L.pre (l.map L.e) S.label f V - z)
  rw [priceScan,priceScan,M.atom,M.target,hs]
  apply congrArg (fun t => scan atOne t ∅ l)
  funext P i
  simp only [q,Interleave.price,Function.comp_apply,side_union,atOne,block_one,he,M.label]

theorem residual :
    R.residual (f ∘ L.side) ∅ l = S.residual f L.pre (l.map L.e) := by
  rw [Scene.residual,Scene.residual,scanWeighted,scanWeighted,weighted,weighted,
    M.h,M.u,M.N]
  apply congrArg₂ (· + ·)
  · apply congrArg (8 * mult Z * S.h * ·)
    rw [pairEnergy,pairEnergy]
    exact congrArg₂ (· + ·) (congrArg (2 * ·) (M.local_price f l M.left))
      (M.local_price f l M.right)
  · apply congrArg (S.u * ·)
    apply sum_congr rfl
    intro z _
    exact M.local_price f l (U := masks S.N R.b S.u R.q R.z z)
      (V := masks S.N S.b S.u S.q S.z z) (by
        intro i
        simpa only [M.u] using M.slot z i)

theorem J {Z' : Type} [Fintype Z'] {W : R.Witness Z'} {W' : S.Witness Z'}
    (hz : ∀ t i, W.z t i = W'.z t (M.e i)) :
    W.J (f ∘ L.side) ∅ l = W'.J f L.pre (l.map L.e) := by
  refine sum_congr rfl fun t _ => LiveProgress.Relabel.width M.e ?_ M.q (hz t)
  intro U
  exact M.table f l (fun i => (mem_map' (f := M.e.toEmbedding)).symm)

end
end SFM.Repair.Port.Mirror
