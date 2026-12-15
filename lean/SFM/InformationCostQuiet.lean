module

public import SFM.InformationCostReady
public import SFM.FilterInitial

/-!
# Lifting the first quiet slab visit

All of the proposed slab observations are deterministic functions of
the row and the already paid addresses. At a quiet visit the host has
the prospective losses on its finite prior. These are exactly the full
history losses required for the exclusion estimate.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior Budget Movement Information RelativeGain Resample
open FilterTail RestrictionAudit FiniteMenu
open scoped Classical
noncomputable section

variable {Ω Code α A R Y ι B σ τ ε L : Type} {S : List (Finset α) → Type}
    [Fintype α] [DecidableEq α] [Fintype L] [Fintype ι]

structure SlabVisit (f : ι → Finset α → ℝ) (X : L → ι → Bool)
    (D : Source ι (Finset α) σ ε) (F : Finset (Kernels.Form (Finset α)))
    (s : Scale) (n T : ℕ) (b : ℝ) (r : State ι (Finset α) σ) (hr : r.positive)
    (excluded : ι → Prop) where
  m : ℕ
  size : (m : ℝ) ≤ s.n
  labels : Fin m → Labels α (Fin (slabSize s))
  forest : Fin m → Finset (L × L)
  incumbent : Finset α
  paid : incumbent ∈ r.paid
  tail : ∀ i, 0 < (r.rows hr).p i →
    (below (values labels (f i)) (f i incumbent)).card ≤ tailCap s
  edges : ∀ j, (forest j).card ≤ slabSize s
  lengths : ∀ j e, e ∈ forest j →
    let d := prob (r.rows hr).p (fun i => X e.1 i ≠ X e.2 i)
    1 / (n : ℝ)^3 ≤ d ∧ d ≤ edgeCap s
  quiet : ∀ hf : Local.family α (Fin (slabSize s)) ⊆ F, ∀ j,
    drop (r.rows hr) X (D.words X s n T r) b s.n
      (fun i => planLog (f i) r.paid (planned labels incumbent hf j)) ≤ probeAllowance s
  rule : ∀ i, 0 < (r.rows hr).p i → excluded i →
    firstLoss X forest (fun j => values labels (f j)) (fun j => f j incumbent) i

namespace Macro.Ready
variable [Fintype B] [Fintype R]
    {P : Kernels.Problem Ω Code (Finset α) A R Y S}
    {M : Macro ι (Finset α) R Y B σ τ S} {π : Kernels.Law Ω ι} {z : σ} {T : ℕ}
    {u : Stop (M.history P π z T)} {a : Point ι R B T} {r : State ι (Finset α) σ}
    (v : Ready P M π z T u a r)
    {D : Source ι (Finset α) σ ε} (hs : D.stores P π.sample M z)
    {s : Scale} {n : ℕ} {b : ℝ} {F : Finset (Kernels.Form (Finset α))}
    {f : ι → Finset α → ℝ} {X : L → ι → Bool} {excluded : ι → Prop}
    {initial : Point ι R B T → Prop}

/-- This is a construction of the data on the stopped probability
space, not a separate requirement on all its future branches. -/
def quiet (A : SlabVisit f X D F s n T b r v.positive excluded)
    (hr : ∀ w, 0 < kernel (M.history P π z T).μ u.view a w → initial w → excluded w.1) :
    FilterEpoch.Quiet (fun w => f w.1) (bits Prod.fst X) (D.log P M π z).erase
      F s n T b u a v.support initial where
  m := A.m
  size := A.size
  labels := A.labels
  forest := A.forest
  history := r.paid
  incumbent := A.incumbent
  paid := A.paid
  tail w hw := A.tail w.1 (v.row_pos hw)
  edges := A.edges
  lengths j e he := by
    have hh : prob (kernel (M.history P π z T).μ u.view a)
        (fun w => bits Prod.fst X e.1 w ≠ bits Prod.fst X e.2 w) =
        prob (r.rows v.positive).p (fun i => X e.1 i ≠ X e.2 i) :=
      v.projects.probability (fun i => X e.1 i ≠ X e.2 i)
    dsimp only
    rw [hh]
    exact A.lengths j e he
  none hf j := (v.gain D hs X s n b
    (fun i => planLog (f i) r.paid (planned A.labels A.incumbent hf j))).trans_le
      (A.quiet hf j)
  rule w hw hx := A.rule w.1 (v.row_pos hw) (hr w hw hx)

end Macro.Ready
end
end SFM.InformationCost
