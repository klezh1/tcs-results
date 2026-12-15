module

public import SFM.PriorCommonBook
public import SFM.PriceTransportEraseQuiet
public import SFM.PriceTransportEraseReuse
public import SFM.FilterCommonReuse

/-!
# Choosing how much to rebuild

On the first visit we buy every row. We do the same when a local
repair would have a larger certified load than an entire rebuild.
Otherwise we retain all compatible stored shifts, whether or not
their fresh trial needs to be repeated.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open LiveProgress.Reset LiveProgress.Reset.Projection Sparse.Parity
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n} {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
  (h : Large s n) (U : Retainer s n ι)

local notation "D₀" => R.design h
local notation "P₀" => R.center.projection.active
local notation "J₀" => R.picture.projection
local notation "q₀" => retainedRows u E


structure SplitRows where
  z : ℝ
  full : (R.design h).FreshRows
  patch : (R.design h).FreshRows
  nonneg : 0 ≤ z
  small : z ≤ s.p 31999750
  budgeted : f.cache ≠ none → z ≤ changedUnits π u hu b E f
  whole : (R.design h).Loads R.center.projection.active full z
  localCost : (R.design h).PatchLoads R.center.projection.active patch z
  apart : ∀ j i w, patch j i w → ¬ full j i w
  retained : ∀ j i w, ¬ full j i w → (R.design h).height j i ≤ s.n ^ ((-1:ℝ)/3) →
    U.presents R.picture.projection (R.design h) (fun i => (π.sample i).val)
      g.labels u.paid (retainedRows u E) h j i w
  old : ∀ j i w, ¬ full j i w → ¬ patch j i w →
    PortableStrip R.picture.projection (R.design h) M (fun i => (π.sample i).val)
      g.labels u.paid (retainedRows u E) h g.size_le R.picture.birth.card j i w

theorem rebuild_all (hl : f.cache ≠ none → s.p 31999750 ≤ changedUnits π u hu b E f) :
    Nonempty (R.SplitRows h U) := by
  have nn : 0 ≤ 863*s.p 31999680 := mul_nonneg (by norm_num) (s.nn _)
  have sm : 863*s.p 31999680 ≤ s.p 31999750 := by
    have h₁ := s.step_le (show (31999680:ℤ) < 31999681 by decide)
    have h₂ := s.step_le (show (31999681:ℤ) < 31999750 by decide)
    linarith only [h₁,h₂,s.nn 31999680]
  refine ⟨⟨_,fun _ _ _ => True,fun _ _ _ => False,nn,sm,fun hc => sm.trans (hl hc),
    (D₀).all_loads P₀ _ (R.picture.screen.sites R.picture.count),?_,
    fun _ _ _ h => h.elim,fun _ _ _ h => (h trivial).elim,fun _ _ _ h => (h trivial).elim⟩⟩
  exact Design.patchLoads_of_bound _ _ _ nn (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)

variable (hist : f.StripHistory (sideBook G π M h U) u b E)
include hist

theorem split_rows : Nonempty (R.SplitRows h U) := by
  by_cases hc : f.cache = none
  · exact R.rebuild_all h U (fun z => (z hc).elim)
  by_cases hn : changedUnits π u hu b E f ≤ s.p 31999750
  · have hw : f.registers.watch ≠ none := mt R.work.watch.mpr hc
    obtain ⟨W,hW⟩ := Option.ne_none_iff_exists'.mp hw
    obtain ⟨Y,hY⟩ := Option.ne_none_iff_exists'.mp (mt R.work.ready.empty.mp hw)
    obtain ⟨P,_,hp,hc⟩ := hist W Y hW hY
    refine ⟨⟨_,R.fullRows h P hY,R.patchRows h P hY,changedUnits_nn π u hu b E f,hn,
      fun _ => le_rfl,fun j i => (R.full_loads h P hY j i).trans (common_le_changed _ _ _ _ _ _),
      R.patch_loads h P hY,R.disjoint_masks h P hY,?_,?_⟩⟩
    · intro j i w hf hs
      obtain ⟨k,q⟩ := R.common_rows h P hY hW j i w hf hs
      exact U.pass (P.earlier_phases R.picture (R.last_birth hY) h U hc) q hs
    · intro j i w hf ht
      exact R.reuse_strip h P hY hW hp j i w hf ht
  exact R.rebuild_all h U (fun _ => le_of_not_ge hn)

theorem quiet_book (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) :
    R.QuietStrips (sideBook G π M h U) := by
  apply R.quiet_strips _ ha _ hist
  obtain ⟨_,Y,hr⟩ := R.reused ha
  have hw := R.center.anchor.quiet (fun hk => ha (.inr hk))
  obtain ⟨P,_,_,hc⟩ := hist _ Y hw hr.latest
  exact P.quiet_phases h U R.picture (R.work.recent Y hr.latest) hc

end
end SFM.Prior.Control.Station
