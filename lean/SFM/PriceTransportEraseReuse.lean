module
public import SFM.PriceTransportEraseView
public import SFM.RelativeGainMaskReuse

/-!
# Reuse outside the two fresh sparse masks

An unchanged angular window reuses its old receipt. A window whose
new local support has disappeared uses the empty receipt even when
the ambient label set is nonempty.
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


  (hW : f.registers.watch = some W)
  (hp : P.stripsPaid u.paid (retainedRows u E) h M)

local notation "D₀" => R.design h
local notation "J₀" => R.center.projection

include hW hp

set_option maxHeartbeats 480000 in
theorem reuse_strip (j : Design.Entries (Index g.size) (MemoryAt.Position G g) n)
    (i : (D₀).Groups j) (w : Rows (n^2))
    (hfull : ¬R.fullRows h P hY j i w) (hpatch : ¬R.patchRows h P hY j i w) :
    PortableStrip J₀ D₀ M (fun o => (π.sample o).val) g.labels u.paid (retainedRows u E)
      h g.size_le R.picture.birth.card j i w := by
  rcases R.same_or_empty h P hY hW j i w hfull hpatch with hem | ⟨k,p,hg⟩
  · exact PortableStrip.inactive (J := J₀) (D := D₀) (M := M)
      (f := fun o => (π.sample o).val) (ρ := g.labels) (paid := u.paid)
      (rows := retainedRows u E) h g.size_le R.picture.birth.card j i w hem
  intro _ _ _ _ _ J' _ D' i' e guard
  exact P.earlier_strips R.picture (R.last_birth hY) h hp j k w J' D' i'
    (p.trans e) (SameStrip.guard_trans hg guard)

set_option maxHeartbeats 480000 in
theorem reuse_strips {paid : List (SetAt n)} {rows : Finset ι}
    (hpaid : u.paid ⊆ paid) (hrows : rows ⊆ retainedRows u E)
    (full : ∀ j i w, R.fullRows h P hY j i w →
      PortableStrip J₀ D₀ M (fun o => (π.sample o).val) g.labels paid rows h g.size_le R.picture.birth.card j i w)
    (patch : ∀ j i w, R.patchRows h P hY j i w →
      PortableStrip J₀ D₀ M (fun o => (π.sample o).val) g.labels paid rows h g.size_le R.picture.birth.card j i w) :
    R.picture.stripsPaid paid rows h M := by
  intro j i w
  by_cases hf : R.fullRows h P hY j i w
  · exact full j i w hf
  by_cases hk : R.patchRows h P hY j i w
  · exact patch j i w hk
  exact PortableStrip.restrict (hm := g.size_le) (hv := R.picture.birth.card)
    (R.reuse_strip h P hY hW hp j i w hf hk) hpaid hrows

end
end SFM.Prior.Control.Station
