module

public import SFM.RelativeGainFreshLoads
public import SFM.RelativeGainCommonWidth
public import SFM.RelativeGainStripUnits
public import SFM.CenterUpdateCommonView

/-!
# Splitting the sparse comparison purchase at a previous visit

On a geometric reset we first reserve the affected fine rows for a
complete purchase. A disjoint set of rows needs only a patch. The
first charge counts angular positions and the second counts labels.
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
include R hY in
theorem last_birth : Y.base.μ = (A₀).base.μ := (R.work.ready.recent Y hY).2.1

local notation "h₀" => R.last_birth hY

def fullRows : (D₀).FreshRows := fun j i w =>
  R₀ ∧ (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3) ∧
    (P.earlier R.picture h₀).charged R.picture.screen ((D₀).height j i) i.2 w

def changedSlot (π : Input n ι) (u : Desk T G ι C) (hu : u.positive) (b : ℕ)
    (E : Epoch g ι) (f : File s G ι C g) (Y : MemoryAt s G ι g)
    (k : MemoryAt.Position G g) :=
  (G.radius k.1 ≤ s.p (-960000) ∧
    (f.registers.visit u.data.past.time (u.rows hu) E).piece (target π) b k ≠
      Y.piece (target π) b k) ∨
  (f.registers.reset (target π) b u.data.past.time (u.rows hu) E ∧
    s.p (-11000000) ≤ G.radius k.1)

def patchRows : (D₀).FreshRows := fun j i w =>
  ¬ R.fullRows h P hY j i w ∧ ((D₀).rowSupport V₀ j i w).Nonempty ∧
    changedSlot π u hu b E f Y j.1

theorem full_small (j : Design.Entries (Index g.size) (MemoryAt.Position G g) n)
    (i : (D₀).Groups j) (w : Rows (n^2)) (hw : R.fullRows h P hY j i w) :
    (D₀).height j i ≤ s.n ^ ((-1:ℝ)/3) := hw.2.1

theorem disjoint_masks (j : Design.Entries (Index g.size) (MemoryAt.Position G g) n)
    (i : (D₀).Groups j) (w : Rows (n^2)) (hw : R.patchRows h P hY j i w) :
    ¬ R.fullRows h P hY j i w := hw.1

include R hY in
theorem changed_price (k : MemoryAt.Position G g)
    (hk : changedSlot π u hu b E f Y k) :
    ((A₀).piece (target π) b k).card ≤ changedUnits π u hu b E f := by
  rcases hk with ⟨hl,hd⟩|⟨hr,hc⟩
  · have ne : (A₀).piece (target π) b k ≠ MemoryAt.prior (target π) b f.registers.latest k := by
      rw [hY]
      exact hd
    exact ((A₀).piece_charge (target π) b f.registers.latest k hl ne).trans
      (le_add_of_nonneg_right (commonUnits_nn π u hu b E f))
  · refine le_trans ?_ (common_le_changed π u hu b E f)
    rw [commonUnits,Registers.price,ite_eq_left hr,mul_one]
    exact MemoryAt.View.piece_bound _ _ _ R.picture k hc

theorem patch_loads :
    (D₀).PatchLoads V₀ (R.patchRows h P hY) (changedUnits π u hu b E f) := by
  apply Design.patchLoads_of_bound _ _ _ (changedUnits_nn π u hu b E f)
    (fun _ _ _ hw => hw.2.1)
  intro j i w hw
  exact (congrArg (fun z => (Finset.card z : ℝ)) (R.picture.active j.1)).trans_le
    (R.changed_price hY j.1 hw.2.2)

end
end SFM.Prior.Control.Station
