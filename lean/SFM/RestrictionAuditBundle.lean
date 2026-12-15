module

public import SFM.RestrictionAuditMixedStock
public import SFM.PriceTransportBundle

/-!
# Catalogue membership for the installed score bundle

Even the ground-set sizes of individual bins may be determined by the
scores. The common finite stock only uses the live size, priorities,
and public bounds on positions and mask counts.
-/

@[expose] public section
namespace SFM.RestrictionAudit.MarkStock
open Finset MeasuredSample MeasuredSample.Mesh PriceTransport Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α Ω β δ Z : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    [Fintype Z] [LinearOrder β] [LinearOrder δ] {h : History α}
    (E : Finset (Ω ↪ β)) (P K L R k J : ℕ)

theorem bundle_mem {m : ℕ → ℕ} (s : Scores Ω (Signs Z)) (θ : ℝ) (e : ∀ b, Fin (m b) ↪ Ω)
    (proj : Finset Ω → Finset α) (hpj : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    {priority : Ω ↪ β} (targets : ∀ m, Option (Fin m) ↪ δ)
    (rep : ∀ b, Fin (m b) → Option (Fin (m b)))
    (he : priority ∈ E) (hp : ∀ i, s.pos i ≤ P)
    (hk : Fintype.card (Signs Z × Fin (2 * s.K)) ≤ K)
    {S : Finset ℕ} (hs : S.card ≤ Fintype.card Ω)
    {a : Bundle.Records (fun b => Fin (m b))}
    (ha : Bundle.Stored S (fun b => Bin.ofScores s θ b (e b) proj hpj
      ((e b).trans priority) (targets (m b)) (rep b)) L R k h a) :
    let p := fun b => Bin.ofScores s θ b (e b) proj hpj ((e b).trans priority) (targets (m b)) (rep b)
    (Bundle.bill S p a L J, Bundle.draw S p e a L J) ∈
      mix (scores E P K L R k J α targets) (Fintype.card Ω) := by
  let p := fun b => Bin.ofScores s θ b (e b) proj hpj ((e b).trans priority) (targets (m b)) (rep b)
  exact mix_mem _ _ (M := Bundle.amount p a L J) (v := Bundle.component p e a L J)
    hs (fun b hb => scores_mem E P K L R k J s θ b (e b) proj hpj targets (rep b)
      he hp hk (ha.1 b hb) (some ∘ e b))

end
end SFM.RestrictionAudit.MarkStock
