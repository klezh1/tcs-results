module

public import SFM.EpochCountsWatchBudget
public import SFM.EpochCountsWatchClass
public import SFM.EpochCountsWatchTally

/-!
# The controller's reset bill after epoch feedback

Only numerical size conditions, local proposals, and feedback on this
same execution are needed. The first reset is included in full.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open Ticks.History (matchingFactor)
open EpochCounts (Grid Slot decks)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {W : Task T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t j k : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

namespace Valid
variable (v : F.Valid (W.review s π) s π) (c : F.Records (W.review s π) π ρ)
include v c

theorem reset_cost {C : ℕ} (bounds : Bounds s (Index n) n C (horizon (Index n) T))
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1)
    (cycle : Feedback s (F.epochs π) (F.omitted π)) :
    F.average π F.meter.reset ≤ s.p 34624000 := by
  let K := F.watches π ρ
  let U := v.counts bounds.actual D
  have hs := sizes D bounds.actual hm
  refine U.plus_starts hs (EpochCounts.Marking.bands_small s hs.factor)
    (v.covered bounds.actual c) ((F.calendar π).begun T) cycle (F.moved π ρ) ?_ _ ?_
  · exact FilterTrigger.from_history (F.erase π) (K.entry T) (K.exit T) (F.watchBirth π ρ)
      (labels π) bounds (K.intervals T) (F.moved π ρ) (fun _ _ _ h => h)
  · intro a ha
    obtain ⟨h₁,h₂⟩ := v.marked_table bounds.actual ρ a
    exact (v.tally c ha).trans (add_le_add le_rfl
      (U.reset_path (K.entry T) (K.exit T) (F.watchBirth π ρ) (K.intervals T)
        (F.repeated π ρ) (F.moved π ρ) (v.pastMarks bounds.actual ρ) a h₁ h₂
        (fun _ h => v.classified c bounds.actual h)))

end Valid
end
end SFM.Prior.Control.Program
