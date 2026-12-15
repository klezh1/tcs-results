module

public import SFM.RelativeGainSplitMasks

/-!
# The common-row tariff

The mask is empty without a reset. At a reset it contains exactly
those fine rows flagged by the geometric trace.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open LiveProgress.Reset LiveProgress.Reset.Projection Sparse.Parity
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)

  (h : Large s n) {Y W : MemoryAt s G ι g} (P : MemoryAt.View (target π) b Y W)
  (hY : f.registers.latest = some Y)

local notation "A₀" => f.registers.visit u.data.past.time (u.rows hu) E
local notation "R₀" => f.registers.reset (target π) b u.data.past.time (u.rows hu) E
local notation "D₀" => R.design h
local notation "V₀" => R.center.projection.active
local notation "h₀" => R.last_birth hY

theorem full_loads :
    (D₀).Loads V₀ (R.fullRows h P hY) (commonUnits π u hu b E f) := by
  intro j i
  by_cases hr : R₀ ∧ (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3)
  · have he : R.fullRows h P hY j i =
        (P.earlier R.picture h₀).charged R.picture.screen ((D₀).height j i) i.2 := by
      funext w
      exact propext ⟨fun hw => hw.2.2,fun hw => ⟨hr.1,hr.2,hw⟩⟩
    rw [he,commonUnits,Registers.price,ite_eq_left hr.1,mul_one]
    exact (P.earlier R.picture h₀).common_charged_load R.picture.screen
      R.picture.projection.active i.2 h
      (P.advance R.picture (R.work.ready.recent Y hY).2.2.2) R.picture.count
      ((D₀).sparseBands V₀ j i) (hr.2.trans ((Repair.third s).2.trans (s.mono (by decide))))
  · have he : univ.filter (R.fullRows h P hY j i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      have h' := (mem_filter.mp hw).2
      exact hr ⟨h'.1,h'.2.1⟩
    rw [rowLoad,he,sum_empty,Nat.cast_zero]
    exact commonUnits_nn π u hu b E f

variable (hW : f.registers.watch = some W)
    (j : Design.Entries (Index g.size) (MemoryAt.Position G g) n)
    (i : (R.design h).Groups j) (w : Rows (n^2)) (hf : ¬ R.fullRows h P hY j i w)

include hW hf in
theorem common_rows (ht : (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3)) :
    ∃ k : (P.resident R.picture h₀ h).Groups j,
      CommonStrip (P.project R.picture h₀) R.picture.projection
        (P.resident R.picture h₀ h) D₀ j k i w := by
  by_cases hr : R₀
  · exact P.reset_common R.picture h₀ h j i w (R.work.ready.recent Y hY).2.2.2
      (fun hc => hf ⟨hr,ht,hc⟩)
  · have he : W = R.center.anchor.old := Option.some.inj
      (hW.symm.trans (R.center.anchor.quiet hr))
    subst W
    exact P.quiet_common h₀ h j w R.picture i (R.work.recent Y hY)

end
end SFM.Prior.Control.Station
