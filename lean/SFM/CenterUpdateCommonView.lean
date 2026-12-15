module

public import SFM.CenterUpdateCommonReuse
public import SFM.CenterUpdateSliceGuard

/-!
# Reusing common sparse masks across all support changes
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt.View
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open LiveProgress.Reset.Projection
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W A' W' : MemoryAt s G ι g} (P : View X b A W) (Q : View X b A' W')
    (he : A.base.μ = A'.base.μ) (h : Large s n)
    (j : Reset.Design.Entries (Index g.size) (Position G g) n)
    (i' : (Q.design h).Groups j) (w : Sparse.Parity.Rows (n^2))

theorem reset_common (hz : A.marks X b = A'.base.old)
    (hr : ¬ (P.earlier Q he).charged Q.screen ((Q.design h).height j i') i'.2 w) :
    ∃ i : (P.resident Q he h).Groups j,
      CommonStrip (P.project Q he) Q.projection (P.resident Q he h) (Q.design h) j i i' w :=
  CommonStrip.reset (P.project Q he) Q.projection (P.resident Q he h) (Q.design h) j i' w
    (P.advance Q hz) (P.common Q he h) (P.earlier Q he).high_slot.1 Q.high
    (congrFun (P.depth_eq Q he h) j.1) hr

theorem quiet_common (Q : View X b A' W) (i' : (Q.design h).Groups j)
    (hg : A'.E.live = A.E.live ∨ A'.E.live.size < A.E.live.size) :
    ∃ i : (P.resident Q he h).Groups j,
      CommonStrip (P.project Q he) Q.projection (P.resident Q he h) (Q.design h) j i i' w :=
  CommonStrip.quiet (P.project Q he) (P.resident Q he h) j w Q.projection (Q.design h) i'
    (P.same_marks Q) (P.same_position Q he) (P.same_live Q hg)
    (P.same_bank Q he h) (P.same_auxiliary Q he h) (congrFun (P.depth_eq Q he h) j.1)

end
end SFM.Prior.Control.MemoryAt.View
