module

public import SFM.InformationCostQuiet
public import SFM.FilterBand

/-!
# Passing the actual birth slabs to the first quiet test

The surviving slabs need not be numbered ahead of time. Enumerating
them only at the final accounting step leaves each chosen experiment,
improvement value, and edge set unchanged.
-/

@[expose] public section
namespace SFM.InformationCost.SlabVisit
open Finset Prior Budget Movement Information Resample
open FilterTail RestrictionAudit FiniteMenu
open scoped Classical
noncomputable section

variable {α ι σ ε L Z : Type} [Fintype α] [DecidableEq α]
    [Fintype L] [Fintype ι] [Fintype Z]
    {f : ι → Finset α → ℝ} {X : L → ι → Bool}
    {D : Source ι (Finset α) σ ε} {F : Finset (Kernels.Form (Finset α))}
    {s : Scale} {n T : ℕ} {b : ℝ} {r : State ι (Finset α) σ} {hr : r.positive}
    {excluded : ι → Prop}

/-- The incumbent can be any currently paid set meeting the tail
bound. In particular it need not still be the sampled witness. -/
def family (labels : Z → Labels α (Fin (slabSize s)))
    (forest : Z → Finset (L × L))
    (U : Finset α) (hU : U ∈ r.paid) (hm : (Fintype.card Z : ℝ) ≤ s.n)
    (htail : ∀ i, 0 < (r.rows hr).p i →
      (below (values labels (f i)) (f i U)).card ≤ tailCap s)
    (hl : ∀ z, (forest z).card ≤ slabSize s)
    (hd : ∀ z e, e ∈ forest z →
      let d := prob (r.rows hr).p (fun i => X e.1 i ≠ X e.2 i)
      1 / (n : ℝ)^3 ≤ d ∧ d ≤ edgeCap s)
    (hq : ∀ hf : Local.family α (Fin (slabSize s)) ⊆ F, ∀ z,
      drop (r.rows hr) X (D.words X s n T r) b s.n
        (fun i => planLog (f i) r.paid (planned labels U hf z)) ≤ probeAllowance s)
    (hE : ∀ i, 0 < (r.rows hr).p i → excluded i →
      firstLoss X forest (fun j => values labels (f j)) (fun j => f j U) i) :
    SlabVisit f X D F s n T b r hr excluded := by
  let p := Fintype.equivFin Z
  refine ⟨Fintype.card Z,hm,labels ∘ p.symm,forest ∘ p.symm,U,hU,?_,
    fun k => hl (p.symm k),fun k => hd (p.symm k),fun hf k => hq hf (p.symm k),?_⟩
  · intro i hi
    refine le_trans ?_ (htail i hi)
    refine card_le_card_of_injOn p.symm ?_ p.symm.injective.injOn
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
  · intro i hi hx
    obtain ⟨z,_,e,he,hlt,hn⟩ := hE i hi hx
    refine ⟨p z,mem_univ _,e,?_,?_,hn⟩
    · simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he
    · change values labels (f i) (p.symm (p z)) < _
      rwa [Equiv.symm_apply_apply]

/-- Pairs that never disagree have no effect on the exclusion
decision at a positive row. Dropping them avoids a spurious lower
bound on loop lengths or other zero distances. -/
def supported (labels : Z → Labels α (Fin (slabSize s)))
    (forest : Z → Finset (L × L))
    (U : Finset α) (hU : U ∈ r.paid) (hm : (Fintype.card Z : ℝ) ≤ s.n)
    (htail : ∀ i, 0 < (r.rows hr).p i →
      (below (values labels (f i)) (f i U)).card ≤ tailCap s)
    (hl : ∀ z, (forest z).card ≤ slabSize s)
    (hfloor : ∀ e, 0 < FilterEpoch.born (r.rows hr) X e →
      1 / (n : ℝ)^3 ≤ FilterEpoch.born (r.rows hr) X e)
    (hcap : ∀ z e, e ∈ forest z → FilterEpoch.born (r.rows hr) X e ≤ edgeCap s)
    (hq : ∀ hf : Local.family α (Fin (slabSize s)) ⊆ F, ∀ z,
      drop (r.rows hr) X (D.words X s n T r) b s.n
        (fun i => planLog (f i) r.paid (planned labels U hf z)) ≤ probeAllowance s) :
    SlabVisit f X D F s n T b r hr
      (firstLoss X forest (fun j => values labels (f j)) (fun j => f j U)) := by
  let active := fun e => 0 < FilterEpoch.born (r.rows hr) X e
  refine family labels (fun z => (forest z).filter active) U hU hm htail
    (fun z => (card_filter_le _ _).trans (hl z)) ?_ hq ?_
  · intro z e he
    exact ⟨hfloor e (mem_filter.mp he).2, hcap z e (mem_filter.mp he).1⟩
  · rintro i hi ⟨z,hz,e,he,hlt,hx⟩
    refine ⟨z,hz,e,mem_filter.mpr ⟨he,?_⟩,hlt,hx⟩
    unfold active FilterEpoch.born prob
    apply sum_pos'
    · intro j _
      exact mul_nonneg ((r.rows hr).nonneg j) (by unfold flag; split <;> simp)
    · exact ⟨i,mem_univ _,by simpa [flag,FilterEpoch.split,hx] using hi⟩

end
end SFM.InformationCost.SlabVisit
