module

public import SFM.SlabLocalNode
public import SFM.CenterUpdateAnchor
public import SFM.CenterUpdateStored

/-!
# Geometry of a stored anchor on the actual restriction

The projected active labels are the current representatives. Their
separation inequalities therefore concern the exact bits indexed by the
ordinary entropy record, without an extra transfer or a new measurement.
-/

@[expose] public section
namespace SFM.Prior.Control.Registers.Anchor
open Finset Budget RestrictionAudit SlabLocal
open CenterUpdate.Host.Epoch.Projection (back)
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n a b : ℕ} {Ω : Type} [Fintype Ω] {s : Scale} {G : Grid s n}
    {g : Ground n} {E : Epoch g Ω} {μ : Resample.Law Ω} {X : Ω → SetAt n}
    {R : Registers s G Ω g} {ha : (R.visit a μ E).Good X b} (P : R.Anchor X b a μ E ha)
    (hv : E.Valid X μ.p) (hs : E.Stable X μ s)

theorem slab_separation :
    Separation s (P.project hv hs).active.layout μ E.keep (fun i => bits X (E.address i)) :=
  (P.project hv hs).active.slab_separation

theorem slab_count : Fintype.card P.screen.current.Survivor ≤ n := by
  let A := R.frozen.epoch X b ha.opened
  have h₁ := Fintype.card_le_of_injective (back P.screen) (back P.screen).injective
  have h₂ : Fintype.card A.initial.Survivor ≤ Fintype.card A.SlabIndex :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have h₃ : (Fintype.card A.SlabIndex : ℝ) ≤ 2*s.p 31999680 :=
    Birth.slab_count s A.first.p A.first.p_range
  have hh : 2*s.p 31999680 ≤ n := by
    rw [← ha.opened.scale,← s.unit]
    linarith only [s.nn 31999680,s.step_le (show (31999680 : ℤ) < 32000000 by decide)]
  exact h₁.trans (h₂.trans (Nat.cast_le.mp (h₃.trans hh)))

end
end SFM.Prior.Control.Registers.Anchor
