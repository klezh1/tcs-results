module

public import SFM.CenterUpdateSliceSparse
public import SFM.RepairPortPrice
public import SFM.SparseDesignBudget
public import SFM.LiveProgressRemap

/-!
# The local sparse width is unchanged along a clean interval

Both the fresh coordinates and the common coordinates are evaluated
on exactly the same restricted, normalized table up to relabelling.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.Clean
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse Sparse.Parity
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    {J : Projection W g} {J' : Projection Y g'}
    (h : ℝ) (p : Fin 2) (w : Rows (n^2))
    (C : Clean J J' (BaseField.Windows.lo h (number p w) - h/4)
      (BaseField.Windows.hi h (number p w) + h/4))
    (ρ : Labels (Fin n) (Fin m)) (f : Finset (Fin n) → ℝ)

include C

theorem local_width {β : Type} [Fintype β]
    (z : β → J.active.Index → ℝ) (z' : β → J'.active.Index → ℝ)
    (hz : ∀ i : Region h p w J.active.layout.q, ∀ t, z t i = z' t (C.localEquiv i)) :
    rowWidth h p w J.active.layout.q
      (Competitor.table J.active.layout.A (table (compose ρ g.labels) f)) z =
    rowWidth h p w J'.active.layout.q
      (Competitor.table J'.active.layout.A (table (compose ρ g'.labels) f)) z' := by
  refine sum_congr rfl fun t _ => ?_
  apply LiveProgress.Relabel.width (C.regionEquiv h (number p w))
  · exact C.minor_eq h (number p w) ρ f
  · exact C.q_eq
  · exact fun i => hz i t

variable {d : ℕ} {k k' : E.SlotIndex}
    (D : Design W.current k n d) (D' : Design Y.current k' n d)
    (j : Design.Entries (Index m) E.SlotIndex n)

theorem row_budget (fixed : C.Fixed D D') (sheet : C.Sheet D D' j.1) :
    budget h p w J.active.layout.q
      (Competitor.table J.active.layout.A (table (compose ρ g.labels) f))
      (D.fresh J.active j) (D.both J.active) =
    budget h p w J'.active.layout.q
      (Competitor.table J'.active.layout.A (table (compose ρ g'.labels) f))
      (D'.fresh J'.active j) (D'.both J'.active) :=
  congrArg₂ (· + ·)
    (C.local_width h p w ρ f _ _ (fun i t => C.fresh_eq D D' j.1 sheet i j.2 t))
    (C.local_width h p w ρ f _ _ (C.signed_eq D D' fixed))

end
end SFM.LiveProgress.Reset.Projection.Clean
