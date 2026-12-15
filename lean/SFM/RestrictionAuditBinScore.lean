module

public import SFM.RestrictionAuditBinStage
public import SFM.RestrictionAuditOrders
public import SFM.MeasuredSampleBinScore

/-!
# Canonical score-bin measurements

The carrier of one bin is Fin m for some m at most the number of
live labels. Restrict the common priority to this carrier, and sort
first by membership count and then by position. The catalogue is
independent of the scores, phase, owner map and projection.
-/

@[expose] public section
namespace SFM.RestrictionAudit.MarkStock
open Finset MeasuredSample MeasuredSample.Mesh PriceTransport Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α Ω β δ Z : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    [Fintype Z] [LinearOrder β] [LinearOrder δ] {h : History α}
    (E : Finset (Ω ↪ β)) (P K L R k J : ℕ)

def sources (m : ℕ) :=
  Orders.sort (Orders.sort (Orders.restrict E (Fin m)) K) P

def scores (α : Type) [Fintype α] [DecidableEq α] (targets : ∀ m, Option (Fin m) ↪ δ) :
    Finset (MarkAtom α Ω) :=
  (range (Fintype.card Ω + 1)).biUnion fun m =>
    projected (sources E P K m) {targets m} K L R k J α Ω

theorem scores_mem {m : ℕ} (s : Scores Ω (Signs Z)) (θ : ℝ) (b : ℕ) (e : Fin m ↪ Ω)
    (proj : Finset Ω → Finset α) (hpj : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    {priority : Ω ↪ β} (targets : ∀ m, Option (Fin m) ↪ δ) (rep : Fin m → Option (Fin m))
    (he : priority ∈ E) (hp : ∀ i, s.pos i ≤ P)
    (hk : Fintype.card (Signs Z × Fin (2 * s.K)) ≤ K)
    {a : Bin.Records (Fin m)}
    (ha : (Bin.ofScores s θ b e proj hpj (e.trans priority) (targets m) rep).Stocked L R k h a)
    (r : Fin m → Option Ω) :
    let p := Bin.ofScores s θ b e proj hpj (e.trans priority) (targets m) rep
    (p.total a L J, Marks.project r (p.draw a L J)) ∈ scores E P K L R k J α targets := by
  have hm : m ≤ Fintype.card Ω := by simpa using Fintype.card_le_of_injective e e.injective
  have hc (i : Fin m) : s.restrictCount θ e i ≤ K :=
    (CountSort.count_bound (s.masks θ) (e i)).trans hk
  have hs : s.source θ e (e.trans priority) ∈ sources E P K m :=
    Orders.sort_mem _ P (Orders.sort_mem _ K (Orders.restrict_mem E he e) hc)
      (fun i => hp (e i))
  exact mem_biUnion.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le hm),
    projected_mem (sources E P K m) {targets m} K L R k J
      (p := Bin.ofScores s θ b e proj hpj (e.trans priority) (targets m) rep) hs (mem_singleton_self _) hc ha r⟩

end
end SFM.RestrictionAudit.MarkStock
