module

public import SFM.LiveProgressResolve
public import SFM.SlabLocalScaleBounds
public import SFM.RelativeGainData
public import SFM.EpochCountsTotals
public import SFM.EpochCountsProgress

/-!
# Combining the presentations at one live posterior

The paid observations are shared by all candidate tests. The first
bundle is the primary catalog. The second contains the selected
sparse tiles, with one presentation per tile. All group capacities
and distortion estimates are charged using the same physical size.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit InformationCost LiveProgress LiveProgress.Reset
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n} {b t : ℕ}
    {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {E : Epoch g ι} {f : File s G ι C g}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K) (h : Large s n)

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h
local notation "Y₀" => R.picture.strips h
local notation "t₀" => Design.scale P₀ R.center.birth.slot
local notation "w₀" => Design.both D₀ P₀

open BaseField InternalPrice

theorem support_bound (a : R.center.birth.SlotIndex) :
    R.center.anchor.screen.current.G.factor a ^ 2 *
      ((R.center.anchor.screen.current.G.outside a)ᶜ.card : ℝ) ≤ s.p (-16) :=
  by
    have hx := ((f.registers.visit u.data.past.time (u.rows hu) E).row (target π) b R.center.checked).bound a
    have hd : (fun (i j : Index g.size) => Classical.propDecidable (i = j)) =
        (inferInstance : DecidableEq (Index g.size)) := Subsingleton.elim _ _
    rw [hd] at hx
    exact hx

namespace Observed

variable {R h} (A : R.Observed h) (B : Type) [Fintype B] (hp : A.V.frame.Positive)

local notation "L₀" => (overhead n : ℝ)^256
local notation "T₀" => testsAt M π.sample B s u hu

abbrev Primary := Portfolio A.V.frame s T₀ hp L₀ (A.V.frame.integral ((D₀).base P₀))

structure StripsAt (b' : ℕ) where
  X : ∀ j i, (D₀).Tile P₀ A.V.frame Y₀ A.Q j i (b':ℝ)
  sizes : ∀ j i, (X j i).g = Design.groupLimit P₀ n (mesh s) b'
  presented : ∀ j i, Presented (X j i).pair s T₀ hp L₀

abbrev Exterior := Receipts.Outside (ha := R.center.admitted) B hp

theorem data (hM : M.Sized) (hf : (front T G C π h).paid u b E R.nextFile)
    (ext : A.Exterior B hp) (slabs : A.V.frame.SlabTest s T₀)
    (base : A.Primary B hp) {b' : ℕ}
    (hs : Design.divisions (Index g.size) n (mesh s) ≤ b')
    (hb : (b':ℝ) ≤ (overhead n:ℝ)^32) (Z : A.StripsAt B hp b') :
    A.V.frame.Data s T₀ hp := by
  have fm := R.center.birth.card
  have en := R.entry_card h
  have hi := R.active_card
  have hg := h.group_limit fm (D₀).tick P₀ hi hb
  obtain ⟨hL,hk,hd,hK,loss⟩ := h.live_budget fm en hi
  refine (R.front_receipts h hM hf).data (ha := R.center.admitted) B hp A.on_rows A.paid
    h R.center.anchor.slab_count ext A.Q Z.X (N := n) base Z.presented
    (R.factors h) A.sum A.pilot A.tail hL hk hd le_rfl hK slabs loss hs
    (hb.trans (h.cost 32 (by decide))) R.support_bound ?_ h.actual.le ?_
  · exact fun j i => (Z.sizes j i).le.trans hg
  · simp only [Design.Tile.coef,Z.sizes]
    exact h.sparse_total fm (D₀).tick D₀ P₀ hi en hb

end Observed
end
end SFM.Prior.Control.Station
