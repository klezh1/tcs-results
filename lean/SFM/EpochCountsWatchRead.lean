module

public import SFM.EpochCountsWatchClock

/-!
# The reset start condition on the full label universe

A label no longer present on the work ground agrees with its surviving
representative on every row of positive weight. Consequently the gap
floor checked on the current ground extends to every ambient pair.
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

namespace Posting
variable (Q : F.Posting π a g b t) (v : F.Valid A s π) (c : F.Records A π ρ)
include Q

theorem at_stop {r : Stop (F.paths π)} (h : r.time a = t) :
    liveAt (P M) (F.run π) π r a Q.node := by
  refine ⟨Q.here.support,h.trans_le Q.here.time,?_⟩
  change read (P M) (F.run π) π (r.time a) a = _
  rw [h]
  exact Q.here.state

include v

theorem full_gap (ρ : Access D ι H) (i j : Index n) :
    gap Q.E.keep (bits (target π) i) (bits (target π) j) (Q.node.rows Q.here.positive).p =
      (Q.saved ρ).gapAt (target π) (g.classify i) (g.classify j) := by
  have hv := ((v.at_node Q.here).1.2.1.work _ _ _ _ Q.stage).2.1
  change _ = gap Q.E.keep (bits (target π) (g.leader i)) (bits (target π) (g.leader j))
    (Q.node.rows Q.here.positive).p
  rw [gap_eq,gap_eq,prob,prob]
  refine sum_congr rfl fun x _ => ?_
  rcases ((Q.node.rows Q.here.positive).nonneg x).eq_or_lt with h|h
  · simp [← h]
  · have hx := hv x ((Q.node.support Q.here.positive x).mp h)
    simp only [flag,bits,g.bit_leader hx i,g.bit_leader hx j]
    by_cases he : RestrictionAudit.bit (target π x) (g.leader i) =
      RestrictionAudit.bit (target π x) (g.leader j) <;> simp [he]

theorem retention :
    ((source T ι H).now Q.node).retained b = Q.E.keep :=
  funext fun i => propext (v.ordered.retained Q.here Q.stage i)

include c

theorem start_floor (i j : Index n) :
    let m := Q.node.rows Q.here.positive
    let h := gap Q.E.keep (bits (target π) i) (bits (target π) j) m.p
    0 < h → s.p (-32000064) ≤ h / prob m.p Q.E.keep := by
  dsimp only
  rw [Q.full_gap v ρ]
  intro hp
  have hg := (Q.good v c).live
  exact hg.floor (g.classify i) (g.classify j)
    (div_pos hp (lt_of_lt_of_le (by norm_num) hg.half)).ne'

theorem watch_ready (h : Q.resets ρ) :
    FilterTrigger.Ready (F.erase π) ((F.watches π ρ).entry T) (F.watchBirth π ρ)
      (labels π) s (tag T t) a := by
  have hw := Q.at_stop (Q.starts v h)
  refine hw.watch (source T ι H) v.ordered.stores (F.watchBirth π ρ) (bits (target π)) s
    (F.watch_known π ρ _ a) ?_ ?_
  · rw [Q.dated v h,Q.retention v]
    exact (Q.good v c).live.mass
  · rw [Q.dated v h,Q.retention v]
    exact Q.start_floor v c

end Posting
end
end SFM.Prior.Control.Program
