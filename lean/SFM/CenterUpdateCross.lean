module

public import SFM.CenterUpdateAnchor
public import SFM.Anchor

/-!
# The fixed primary metric and a reset's metric

Off the new marks both retained representatives are unchanged. There
the primary term at installation is within a factor two of its original
value throughout the ordinary epoch. The comparison uses no information
from either the current or previous sparse field families.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget
open scoped Classical
noncomputable section

variable {V L Ω : Type*} [Fintype V] [Fintype L] [Fintype Ω] {s : Scale} {n : ℕ}
    (E : Host.Epoch s n V L Ω)

def primary := offset s E.coefficients.a E.first.d

theorem primary_geometry : Anchor.Geometry univ E.primary := by
  have h := offset_pseudo s E.coefficients.nn E.first.d_pseudo E.first.d_le
  exact ⟨⟨E.B.lo,mem_univ _⟩,fun _ _ => h.self _,fun _ _ _ _ => h.symm _ _,
    fun _ _ _ _ _ _ => h.triangle _ _ _⟩

variable {E} {R T : E.Row} {Z : Finset V} (W : E.Watch R T Z)

theorem Watch.base_geometry : Anchor.Geometry univ W.current.G.base := by
  have h := W.current.G.base_pseudo
  exact ⟨⟨E.B.lo,mem_univ _⟩,fun _ _ => h.self _,fun _ _ _ _ => h.symm _ _,
    fun _ _ _ _ _ _ => h.triangle _ _ _⟩

theorem Watch.compare_primary (h : ∀ i ∉ Z, R.visit.rep E.order i = i)
    {i j : V} (hi : i ∉ Z) (hj : j ∉ Z) :
    E.primary i j ≤ 2 * W.current.G.base i j ∧ W.current.G.base i j ≤ 2 * E.primary i j :=
  E.coefficients.compare_unmarked R.visit E.order T.supports R.fresh (xi_small s)
    (R.mass.trans (reject_small s)) (b_small s) W.first h hi hj

end
end SFM.CenterUpdate.Host.Epoch

namespace SFM.Prior.Control
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale} {D : Grid s n}
    {A W : MemoryAt s D ι g} {X : ι → SetAt n} {b : ℕ}
    {ha : A.Good X b} {hw : W.Good X b} {he : W.base.μ = A.base.μ}

theorem MemoryAt.rep_identity (h : A.Unchanged X b W) :
    ∀ i ∉ (A.next X b ha).old,
      (A.asRow X b W ha hw he).visit.rep (A.base.epoch X b ha.opened).order i = i := by
  rw [A.stays X b W ha hw h]
  exact (W.row X b hw).rep_unchanged W.base.sheet W.base.old

namespace Registers.Anchor
variable {R : Registers s D ι g} {t : ℕ} {ν : Law ι} {E : Epoch g ι}
    {hv : (R.visit t ν E).Good X b} (P : R.Anchor X b t ν E hv)

theorem rep_identity :
    ∀ i ∉ ((R.visit t ν E).next X b hv).old,
      ((R.visit t ν E).asRow X b P.old hv P.good P.same).visit.rep
        (R.frozen.epoch X b hv.opened).order i = i :=
  MemoryAt.rep_identity P.unchanged

theorem compare_primary {i j : Index g.size}
    (hi : i ∉ ((R.visit t ν E).next X b hv).old)
    (hj : j ∉ ((R.visit t ν E).next X b hv).old) :
    (R.frozen.epoch X b hv.opened).primary i j ≤ 2 * P.screen.current.G.base i j ∧
      P.screen.current.G.base i j ≤ 2 * (R.frozen.epoch X b hv.opened).primary i j :=
  P.screen.compare_primary P.rep_identity hi hj

end Registers.Anchor
end
end SFM.Prior.Control
