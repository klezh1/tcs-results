module

public import SFM.PriorStationDecision
public import SFM.InformationCostLarge

/-!
# All paths through the controller

The work branch chooses in order whether to identify a permanent pair,
end a drifting epoch, finish the sampling phase, continue cleanup, or
use a live station. After a temporary identification, neither of the
first two choices is possible. This forces the next graph check.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

namespace Work
variable (w : Work L M π u b E f)
include w

theorem checked_station (p : L.Physical M B π hn)
    (ht : t < T) (hi : ((L.task M π hn).review s π).invariant s π t u)
    (hp : ¬f.pending)
    (hs : g.Separated (distance (u.rows hu) (target π)) (s.p (-32000032)))
    (hd : Program.Drift s π (File.view G ι C) u hu f)
    (hc : ¬K.continues) : HasRoute B M.observation (L.task M π hn) π M.target u hu := by
  rcases (K.exited hc).2.2 with ha|⟨ha,hstab,hg⟩
  · exact w.expire B hi hc hd False (fun h => h.elim) (.inr (.inl ha))
  by_cases he : E.live.size = 0
  · have hv := (hi.1.2.1.work g b E f w.stage).2
    exact w.finish B hi hc hd (retained_solution s π u E hu hv.1 hv.2 ha he)
  let A := f.registers.visit u.data.past.time (u.rows hu) E
  by_cases hl : (A.stack (target π) b).Live u.data.past.time
  · have H : Center π u hu b E f := ⟨w.stage,hi.1.2.1,w.ready,hl,ha,hd,hstab⟩
    by_cases hm : ((A.marks (target π) b).card : ℝ) ≤ s.p 2240000
    · have R : Station L M π hn t u hu b E f K :=
        ⟨ht,hi,w,H,hs,hp,hc,hg,Nat.pos_of_ne_zero he,hm⟩
      exact R.route p
    · exact w.expire B hi hc hd True (fun _ => H.checked)
        (.inr (.inr (.inr ⟨trivial,lt_of_not_ge hm⟩)))
  · exact w.expire B hi hc hd False (fun h => h.elim) (.inr (.inr (.inl hl)))

theorem route (p : L.Physical M B π hn)
    (ht : t < T) (hi : ((L.task M π hn).review s π).invariant s π t u)
    (hu : u.positive) : HasRoute B M.observation (L.task M π hn) π M.target u hu := by
  rcases g.ordinary (u.rows hu) (target π) s with hs|⟨m,hm⟩
  · by_cases ha : f.registers.aged (target π) (u.rows hu)
    · exact w.stale B hi ha
    have hd : Program.Drift s π (File.view G ι C) u hu f := not_not.mp ha
    by_cases hp : f.pending
    · exact w.sample_step B hi hp hs hd
    let k := FilterSweep.Control.step (target π) s f.prior (u.rows hu) E f.store
    by_cases hc : k.continues
    · exact w.cleanup B hi hp hs ha hc
    · exact w.checked_station p ht hi hp hs hd hc
  · have hnd : ¬f.due := fun h => hm.not_ge ((w.fresh h hu).1 m.first m.second m.distinct)
    exact ⟨_,Route.identify hi hu (.inr ⟨b,E,f,w.stage⟩) (w.free hnd) m hm⟩

end Work

theorem Inventory.Physical.routes (p : L.Physical M B π hn) (h : Large s n) :
    Routes B M.observation (L.task M π hn) π M.target := by
  intro t ht u hi hu
  cases hs : u.data.stage with
  | openGround g => exact open_step hi hu hs
  | setup g => exact (Installation.of_bounds hi hs h.poly h.bounds).begin_work hu B
  | work g b E f => exact (Inventory.work hi hs).route p ht hi hu
  | answer a => exact stop_step hi hu (by simp [stopped,hs])
  | failed => exact stop_step hi hu (by simp [stopped,hs])

end
end SFM.Prior.Control
