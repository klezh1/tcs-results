module
public import SFM.FilterPrimaryView
public import SFM.FiniteMenuPrimaryPlan

/-!
# Reusing the primary part of a public register

At a fixed watch, the no-contraction property supplies the ground
identity. After a reset, the previous latest register supplies the
common birth and the previous set of marks.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress.Reset LiveProgress.Reset.Projection
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
  {h : Large s n} (hist : f.PrimaryHistory h π M u b E)

local notation "reset₀" => f.registers.reset (target π) b u.data.past.time (u.rows hu) E
local notation "A₀" => f.registers.visit u.data.past.time (u.rows hu) E

include hist in
theorem primary_quiet (hq : ¬ reset₀) (w) :
    PortablePrimary R.picture.projection (R.design h) M (fun i => (π.sample i).val)
      g.labels u.paid (retainedRows u E) w := by
  have hw := R.center.anchor.quiet hq
  have hl : f.registers.latest ≠ none :=
    fun hn => by cases hw.symm.trans (R.work.ready.empty.mp hn)
  obtain ⟨A,ha⟩ := Option.ne_none_iff_exists'.mp hl
  obtain ⟨P,hp⟩ := hist _ A hw ha
  intro _ _ _ _ _ J' _ D' hj hd
  exact P.quiet_primary h R.picture (R.work.recent A ha) (hp w) J' D' hj hd

include hist in
theorem primary_free (hf : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) (w) :
    PortablePrimary R.picture.projection (R.design h) M (fun i => (π.sample i).val)
      g.labels u.paid (retainedRows u E) w :=
  R.primary_quiet hist (Refresh.inactive _ _ _ _ _ _ hf).2 w

include hist in
theorem primary_clean (hc : f.cache ≠ none) (w)
    (hd : ¬ dirty R.picture.projection w) :
    PortablePrimary R.picture.projection (R.design h) M (fun i => (π.sample i).val)
      g.labels u.paid (retainedRows u E) w := by
  have hW : f.registers.watch ≠ none := mt R.work.watch.mpr hc
  obtain ⟨W,hw⟩ := Option.ne_none_iff_exists'.mp hW
  obtain ⟨A,ha⟩ := Option.ne_none_iff_exists'.mp (mt R.work.ready.empty.mp hW)
  obtain ⟨P,hp⟩ := hist W A hw ha
  obtain ⟨_,he,_,hz⟩ := R.work.ready.recent A ha
  intro _ _ _ _ _ J' _ D' hj ht
  exact P.reset_primary R.picture he h hz (hp w) hd J' D' hj ht

end
end SFM.Prior.Control.Station
