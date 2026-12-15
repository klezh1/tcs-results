module

public import SFM.CenterUpdateQuiet
public import SFM.SlabLocalAtomEquiv
public import SFM.LiveProgressModel

/-!
# No contraction can occur without a change of watch

A current temporary name is a representative of a reset zero class.
Mapping representatives to their names on another quiet visit gives
an injection. Thus a sequence of controller restrictions, each constant
or a strict decrease in cardinality, must have been constant.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Budget RestrictionAudit
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')

include J in
theorem unique {i j : Index g.size} (h : R.visit.raw (g.origin i) (g.origin j) = 0) : i = j := by
  by_contra hn
  have hh : T.visit.raw (g.origin i) (g.origin j) = 0 := (W.current.gap_zero _ _).mpr h
  exact ((s.positive _).trans_le (J.separate _ _ hn)).ne' hh

include J J'

theorem embeds : Function.Injective (g'.classify ∘ g.origin) := by
  intro i j h
  have hl : g'.leader (g.origin i) = g'.leader (g.origin j) := g'.leader_eq_iff.mpr h
  have hi : R.visit.raw (g.origin i) (g'.leader (g.origin i)) = 0 :=
    (Y.current.gap_zero _ _).mp (J'.same _)
  have hj : R.visit.raw (g.origin j) (g'.leader (g.origin j)) = 0 :=
    (Y.current.gap_zero _ _).mp (J'.same _)
  apply J.unique
  refine le_antisymm ((R.visit.raw_pseudo.triangle _ (g'.leader (g.origin i)) _).trans ?_)
    (R.visit.raw_nn _ _)
  rw [hi,hl,R.visit.raw_pseudo.symm _ (g.origin j),hj,zero_add]

theorem no_drop : g.size ≤ g'.size := by
  simpa [Index] using Fintype.card_le_of_injective _ (J.embeds J')

theorem same_size : g.size = g'.size := le_antisymm (J.no_drop J') (J'.no_drop J)

theorem same_ground (h : g' = g ∨ g'.size < g.size) : g = g' :=
  (h.resolve_right (J.no_drop J').not_gt).symm

end
end SFM.CenterUpdate.Host.Epoch.Projection

namespace SFM.Prior.Control.MemoryAt.View
open RestrictionAudit
open EpochCounts (Grid)

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W A' : MemoryAt s G ι g} (P : View X b A W) (Q : View X b A' W)

include P Q

theorem no_drop : A.E.live.size = A'.E.live.size :=
  (P.project Q (P.same_birth Q)).same_size Q.projection

theorem same_live (h : A'.E.live = A.E.live ∨ A'.E.live.size < A.E.live.size) :
    A.E.live = A'.E.live :=
  (h.resolve_right (P.no_drop Q).le.not_gt).symm

end SFM.Prior.Control.MemoryAt.View
