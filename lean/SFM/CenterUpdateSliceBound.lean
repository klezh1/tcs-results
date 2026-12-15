module

public import SFM.CenterUpdateSliceSparse
public import SFM.RepairPortOrdinal

/-!
# Transitive records of a clean sparse comparison window
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g') {a b : ℝ}

variable {R'' T'' : E.Row} {Z'' : Finset (Index m)} {V : E.Watch R'' T'' Z''}
    {g'' : Ground m} (J'' : Projection V g'')
    {d : ℕ} {k k' k'' : E.SlotIndex}
    (D : Design W.current k n d) (D' : Design Y.current k' n d) (D'' : Design V.current k'' n d)
    (f : E.SlotIndex)

structure Bound (a b : ℝ) : Prop where
  clean : Clean J J' a b
  fixed : clean.Fixed D D'
  sheet : clean.Sheet D D' f

namespace Clean

variable {J J' J''} (A : Clean J J' a b) (B : Clean J' J'' a b)

theorem equiv_trans (i : Segment J a b) :
    (A.trans B).localEquiv i = B.localEquiv (A.localEquiv i) :=
  Subtype.ext (J''.delegate.injective
    (((A.trans B).delegate_eq i).symm.trans ((A.delegate_eq i).trans (B.delegate_eq _))))

theorem equiv_refl (i : Segment J a b) : (refl J a b).localEquiv i = i :=
  Subtype.ext (J.delegate.injective ((refl J a b).delegate_eq i).symm)

end Clean

namespace Bound

theorem refl (a b : ℝ) : Bound J J D D f a b :=
  ⟨Clean.refl J a b,(Clean.refl J a b).fixed_quiet D D (fun _ _ _ => rfl) rfl,
    (Clean.refl J a b).sheet_quiet D D f rfl rfl⟩

variable {J J' J'' D D' D'' f}

theorem trans (A : Bound J J' D D' f a b) (B : Bound J' J'' D' D'' f a b) :
    Bound J J'' D D'' f a b := by
  refine ⟨A.clean.trans B.clean,⟨?_,?_⟩,⟨A.sheet.depth.trans B.sheet.depth,?_⟩⟩
  · intro i j z
    rw [A.clean.equiv_trans B.clean i]
    exact (A.fixed.bank i j z).trans (B.fixed.bank _ j z)
  · intro i u
    rw [A.clean.equiv_trans B.clean i]
    exact (A.fixed.aux i u).trans (B.fixed.aux _ u)
  · intro i u
    rw [A.clean.equiv_trans B.clean i]
    exact (A.sheet.coordinate i u).trans (B.sheet.coordinate _ u)

end Bound
end
end SFM.LiveProgress.Reset.Projection

