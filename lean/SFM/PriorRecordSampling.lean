module

public import SFM.PriorRecordStart

/-!
# The two branches before the first exclusion

A profitable observation keeps sampling possible. A quiet state instead
uses the paid witness to forecast loss, shrinks the active event and
enters the graph checks without consuming the first-installation credit.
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

theorem early {l : Tape M.I B} {e : TrialAt M π.sample B s u}
    (hu : u.positive)
    (hl : (testAgain e b E (fun _ _ => f.ordinary π b u.data.past.time (u.rows hu))
      False False).supports π u l)
    (hp : posted ((testAgain e b E (fun _ _ => f.ordinary π b u.data.past.time (u.rows hu))
      False False).finish π u l) < s.p 63999968)
    (hpending : f.pending) :
    L.record M π ((testAgain e b E (fun _ _ => f.ordinary π b u.data.past.time (u.rows hu))
      False False).finish π u l) := by
  have r := testAgain.early_saved e b E f hu w.stage w.remembered w.uniform w.ready l hl hp
  refine Work.record (f := f.ordinary π b u.data.past.time (u.rows hu)) (b := b) (E := E)
    ⟨r.stage,r.remembered,r.uniform,r.ready,w.checked.transfer rfl rfl r.paid r.previous,
      w.calibrated,fun i hi => w.supported i (r.previous i hi),File.Screened.init hpending,
      w.sampling,?_,fun h => r.credit _ (w.credit h),w.watch,?_,w.nested,w.recent⟩
  · intro hd
    have : f.phase = Phase.afterMerge := hd
    cases this.symm.trans hpending
  · exact L.preserve w.known rfl rfl rfl rfl rfl rfl (fun _ => id) r.paid r.previous

theorem sample_step (B : Type) [Fintype B]
    (hi : ((L.task M π hn).review s π).invariant s π t u)
    (hp : f.pending)
    (hs : g.Separated (distance (u.rows hu) (target π)) (s.p (-32000032)))
    (hd : Program.Drift s π (File.view G ι C) u hu f) :
    HasRoute B M.observation (L.task M π hn) π M.target u hu := by
  have ho := w.checked.opened
  let R := f.stored π b ho
  apply Probe.route M B hi hu rfl w.stage hp (Probe.standard b ho) R w.checked.good
    f.widths.witness w.checked.paid.sampled (fun _ _ => le_rfl) hs (Probe.current b ho hd)
  · intro e _ q l hl hcost
    exact w.early (e := e) hu hl hcost hp
  · intro _ q l hl hv
    refine (w.passive hu hl hv (fun _ hi => hi.1) (.inl rfl) rfl rfl rfl
      (File.Screened.quiet ho _ _) ?_ ?_).record
    · exact fun h => nomatch h
    · exact fun h => nomatch h

theorem cleanup (B : Type) [Fintype B]
    (hi : ((L.task M π hn).review s π).invariant s π t u) (hp : ¬f.pending)
    (hs : g.Separated (distance (u.rows hu) (target π)) (s.p (-32000032)))
    (ha : ¬f.registers.aged (target π) (u.rows hu)) (hc : K.continues) :
    HasRoute B M.observation (L.task M π hn) π M.target u hu := by
  refine ⟨_,File.resume_route hi w.stage hp hc ?_ M.target ha⟩
  intro l hl hv
  have hsize : K.epoch.live = E.live ∨ K.epoch.live.size < E.live.size := by
    cases K with
    | merge _ m _ => exact .inr m.smaller
    | _ => exact .inl rfl
  refine (w.passive hu hl hv K.retained hsize rfl rfl rfl
    (w.screened.transfer rfl rfl (fun h => (hp h).elim) K.retained)
    (File.cleanup_checked _ _ _ _ _ _ K) ?_).record
  exact fun _ h => ⟨File.cleanup_separated hv h hs,File.cleanup_fresh hv h ha⟩

end Work
end
end SFM.Prior.Control
