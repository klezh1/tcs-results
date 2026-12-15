module

public import SFM.PriorRecordSampling
public import SFM.PriorSweepEnd
public import SFM.CenterUpdateFile
public import SFM.RelativeGainRefreshRoute

/-!
# The decision after the last sweep

A live station records only tests that the controller has already
performed. If the current register prices are zero, an old cache
must be present. Otherwise the measurements must be updated and a
guarded batch certified on its actual public completions.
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

structure Station (L : Inventory T G ι C) (M : FiniteMenu.Global n) (π : Input n ι)
    (hn : 2 ≤ n) (t : ℕ) (u : Desk T G ι C) (hu : u.positive) (b : ℕ)
    (E : Epoch g ι) (f : File s G ι C g)
    (K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store) : Prop where
  time : t < T
  valid : ((L.task M π hn).review s π).invariant s π t u
  work : Work L M π u b E f
  center : Center π u hu b E f
  separated : g.Separated (distance (u.rows hu) (target π)) (s.p (-32000032))
  sampled : ¬f.pending
  swept : ¬K.continues
  graph : FilterSweep.Ready (bits (target π)) s f.prior (u.rows hu)
    (⟨K.store,E.keep⟩ : FilterSweep.Visit (Index n) ι n)
  dimension : 0 < E.live.size
  marks : (((f.registers.visit u.data.past.time (u.rows hu) E).marks (target π) b).card : ℝ) ≤
    s.p 2240000

namespace Station

variable (R : Station L M π hn t u hu b E f K)
include R

theorem running :
    ¬ (countdown s ((L.task M π hn).review s π).hn
      ((L.task M π hn).review s π).rank).done u :=
  fun h => Legal.no_tag s π u R.center.legal h (by simp [enabled,R.work.stage])

theorem registered :
    ∃ e, ∀ i, E.keep i ↔ ∀ j, e ≤ j → j ≤ ((source T ι (File s G ι C)).now u).time →
      ¬ ((source T ι (File s G ι C)).now u).fresh j i := by
  have hb := (R.center.legal.work _ _ _ _ R.work.stage).1
  exact R.work.remembered.registered R.valid.1.1
    ((hb.trans_eq R.valid.1.1.1).trans R.time) R.work.stage

theorem now : ((source T ι (File s G ι C)).now u).time ≤ T :=
  R.valid.1.1.1.trans_le R.time.le

theorem credit : (u.paid.length : ℝ) + Refresh.reserved f ≤ posted u := by
  unfold Refresh.reserved
  split
  · exact R.work.credit ‹_›
  · rw [add_zero]
    exact R.center.legal.balance

theorem watch (d : File s G ι C g)
    (hr : d.registers =
      f.registers.mark (target π) b u.data.past.time (u.rows hu) E R.center.checked) :
    d.registers.watch ≠ none := by
  rw [hr]
  change (f.registers.visit u.data.past.time (u.rows hu) E).refresh (target π) b
    f.registers.watch ≠ none
  unfold MemoryAt.refresh
  split
  · simp
  · next h =>
    exact fun he => h (fun _ hh => by cases he.symm.trans hh)

theorem updated {d : File s G ι C g} (hr : d.registers =
      f.registers.mark (target π) b u.data.past.time (u.rows hu) E R.center.checked)
    (hphase : d.phase = .checking) (hw : d.widths = f.widths)
    (hc : d.cache ≠ none)
    (hs : v.data.stage = .work g b E d) (hm : Remembered v)
    (huv : Uniform (M.observation.exactProblem IsSubmodular) π.sample v)
    (hd : d.registers.Ready (target π) b v.data.past.time)
    (hl : u.paid ⊆ v.paid) (hp : ∀ i, 0 < v.weight i → 0 < u.weight i)
    (hknown : L.holds v b E d) : L.record M π v := by
  have hμ : d.prior = f.prior := by rw [File.prior,hr]; rfl
  have hnp : ¬ d.pending := by simp [File.pending,hphase]
  have hnd : ¬ d.due := by simp [File.due,hphase]
  refine (Work.record (u := v) (b := b) (E := E) (f := d) (L := L) (M := M) (π := π)
    ⟨hs,hm,huv,hd,R.work.checked.transfer hμ hw hl hp,?_,?_,
      R.work.screened.transfer hμ hw (fun h => (R.sampled h).elim) (fun _ => id),
      fun h => (hnp h).elim,fun h => (hnd h).elim,fun h => (hc h).elim,
      iff_of_false hc (R.watch d hr),hknown,?_,?_⟩)
  · rw [hμ]
    exact R.work.calibrated
  · rw [hμ]
    exact fun i hi => R.work.supported i (hp i hi)
  · intro W hW
    rw [hr] at hW
    change (f.registers.visit u.data.past.time (u.rows hu) E).refresh
      (target π) b f.registers.watch = some W at hW
    unfold MemoryAt.refresh at hW
    split at hW
    · cases hW
      exact .inl rfl
    · exact R.work.nested W hW
  · intro Y hY
    rw [hr] at hY
    cases hY
    exact .inl rfl

end Station
end
end SFM.Prior.Control
