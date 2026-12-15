module

public import SFM.CenterUpdateSliceReuse
public import SFM.CenterUpdateNested

/-!
# Recovering the prior sparse comparison at the controller view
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

theorem reset_strip (hz : A.marks X b = A'.base.old)
    (hs : G.radius j.1.1 ≤ s.p (-960000) → A.piece X b j.1 = A'.piece X b j.1)
    (hr : ¬ (P.earlier Q he).charged Q.screen ((Q.design h).height j i') i'.2 w) :
    ∃ i : (P.resident Q he h).Groups j,
      SameStrip (P.project Q he) Q.projection (P.resident Q he h) (Q.design h) j i i' w :=
  reuse_reset (P.project Q he) Q.projection (P.resident Q he h) (Q.design h) j i' w
    (P.advance Q hz) (P.common Q he h) (P.earlier Q he).high_slot.1 Q.high
    (congrFun (P.depth_eq Q he h) j.1) (fun ht => P.outside Q he (hs ht)) hr

theorem quiet_strip (Q : View X b A' W) (i' : (Q.design h).Groups j)
    (hg : A'.E.live = A.E.live ∨ A'.E.live.size < A.E.live.size)
    (hs : G.radius j.1.1 ≤ s.p (-960000) → A.piece X b j.1 = A'.piece X b j.1) :
    ∃ i : (P.resident Q he h).Groups j,
      SameStrip (P.project Q he) Q.projection (P.resident Q he h) (Q.design h) j i i' w := by
  have ho : (P.earlier Q he).current.G.outside j.1 = Q.screen.current.G.outside j.1 := by
    rcases le_or_gt (G.radius j.1.1) (s.p (-960000)) with ht | ht
    · exact P.outside Q he (hs ht)
    exact P.same_high Q he j.1 ht
  exact reuse_strip_quiet (P.project Q he) j w Q.projection (Q.palette h) P.count Q.count
    (P.prior_identity Q he) Q.identity i' (P.same_marks Q) (P.same_position Q he)
    (P.same_live Q hg) ho

end
end SFM.Prior.Control.MemoryAt.View
