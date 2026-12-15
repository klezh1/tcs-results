module

public import SFM.CenterUpdateMemory
public import SFM.CenterUpdateLattice
public import SFM.EpochCountsRegisters

/-!
# Identifying the installed center across ordinary updates

The active anchor is the watch saved by the marking transition.
Even when its original row differs from the current one, the integer
positions are exactly those at installation. The reset operation is
the only way to change the anchor.
-/

@[expose] public section
namespace SFM
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection)
open scoped Classical
noncomputable section

namespace CenterUpdate.Host.Epoch
variable {L Ω : Type*} [Fintype L] [Fintype Ω] {s : Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}

def Standard.embedding (U : E.Standard) : Fin m ↪ ℕ where
  toFun i := E.order (.inr i)
  inj' i j h := by
    simp only [order,priority,U.low,U.high,reduceCtorEq,or_self,ite_false,
      Nat.add_right_cancel_iff] at h
    exact Sum.inr.inj ((Fintype.equivFin (Index m)).injective (Fin.ext h))

theorem Watch.formula (A : E.Watch R T Z) :
    A.current.c = (R.ready.install E.order Z E.endpoints R.ends A.low A.high A.first R.slack
      (by linarith only [s.small (show (-3 : ℤ) < 0 by decide)])).choose := rfl

theorem Watch.same_center (A : E.Watch R T Z) (B : E.Watch R T' Z') (h : Z = Z') :
    A.current.c = B.current.c := by
  subst Z'
  rw [A.formula,B.formula]

theorem Watch.same_position (A : E.Watch R T Z) (B : E.Watch R T' Z') (h : Z = Z') :
    A.position = B.position := by
  subst Z'
  change (fun i : Fin m => Repair.Dyadic.index (mesh s)
    (E.line.intervals.score Z (s.p (-31360000)) A.current.c (.inr i))) =
    (fun i : Fin m => Repair.Dyadic.index (mesh s)
    (E.line.intervals.score Z (s.p (-31360000)) B.current.c (.inr i)))
  rw [A.same_center B rfl]

end CenterUpdate.Host.Epoch

namespace Prior.Control
variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale} {D : Grid s n}

namespace MemoryAt
variable (A : MemoryAt s D ι g) (X : ι → SetAt n) (b : ℕ)
    (W : MemoryAt s D ι g) (ha : A.Good X b) (hw : W.Good X b)
    (he : W.base.μ = A.base.μ) (h : A.Unchanged X b W)

theorem position :
    (A.watch X b W ha hw he h).position = (W.initial X b hw).position := by
  rcases A with ⟨⟨μ,ledger,sheet,old⟩,t,ν,E⟩
  rcases W with ⟨⟨μ',ledger',sheet',old'⟩,t',ν',E'⟩
  change μ' = μ at he
  subst μ'
  exact CenterUpdate.Host.Epoch.Watch.same_position _ _ (stays _ _ _ _ ha hw h)

theorem unchanged_self : A.Unchanged X b A := by
  refine ⟨rfl,fun _ _ => rfl,?_,?_⟩
  · intro i j
    rw [sub_self,abs_zero]
    exact mul_nonneg (s.nn _) (gap_nonneg _ _ _ A.ν.nonneg)
  · intro i j o
    rw [sub_self,abs_zero]
    exact mul_nonneg (s.nn _) (gap_nonneg _ _ _ A.ν.nonneg)

end MemoryAt

namespace Registers
variable (R : Registers s D ι g) (X : ι → SetAt n) (b t : ℕ) (ν : Law ι) (E : Epoch g ι)
    (ha : (R.visit t ν E).Good X b)

structure Anchor where
  old : MemoryAt s D ι g
  chosen : (R.mark X b t ν E ha).watch = some old
  good : old.Good X b
  same : old.base.μ = R.frozen.μ
  unchanged : (R.visit t ν E).Unchanged X b old

def anchor (h : R.Ready X b t) : R.Anchor X b t ν E ha := by
  by_cases hr : R.reset X b t ν E
  · exact ⟨R.visit t ν E,dite_anchor hr,ha,rfl,(R.visit t ν E).unchanged_self X b⟩
  · have hn : ∃ W, R.watch = some W ∧ (R.visit t ν E).Unchanged X b W := by
      unfold reset MemoryAt.reset at hr
      push Not at hr
      exact hr
    let W := hn.choose
    have hw : R.watch = some W := hn.choose_spec.1
    have hv := h.previous _ hw
    refine ⟨W,?_,hv.1,hv.2.1,hn.choose_spec.2⟩
    change (R.visit t ν E).refresh X b R.watch = _
    exact (ite_eq_right hr).trans hw
where
  dite_anchor (hr : R.reset X b t ν E) :
      (R.mark X b t ν E ha).watch = some (R.visit t ν E) := ite_eq_left hr

namespace Anchor
variable {R X b t ν E ha} (P : R.Anchor X b t ν E ha)

theorem screen : (R.frozen.epoch X b ha.opened).Watch
    ((R.visit t ν E).asRow X b P.old ha P.good P.same)
    ((R.visit t ν E).row X b ha) ((R.visit t ν E).next X b ha).old :=
  (R.visit t ν E).watch X b P.old ha P.good P.same P.unchanged

theorem position : P.screen.position = (P.old.initial X b P.good).position :=
  (R.visit t ν E).position X b P.old ha P.good P.same P.unchanged

theorem project (hv : E.Valid X ν.p) (hs : E.Stable X ν s) :
    Projection P.screen E.live :=
  (R.visit t ν E).projected X b ha P.screen hv hs

theorem quiet (hr : ¬R.reset X b t ν E) : R.watch = some P.old := by
  have hc := P.chosen
  change (R.visit t ν E).refresh X b R.watch = some P.old at hc
  exact (ite_eq_right hr).symm.trans hc

theorem reset_now (hr : R.reset X b t ν E) : P.old = R.visit t ν E := by
  have hc := P.chosen
  change (R.visit t ν E).refresh X b R.watch = some P.old at hc
  exact Option.some.inj (hc.symm.trans (ite_eq_left hr))

end Anchor
end Registers
end Prior.Control
end
end SFM
