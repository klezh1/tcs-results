module

public import SFM.InternalPricePilotLottery
public import SFM.BaseFieldLinear

/-!
# Public launch information for the exchange sampler

The orders and the actual phase of each comparison are public on the
retained support. The paid measurements themselves may vary. The
lottery uses no unrevealed data about a table beyond the ratios of
these measurements.
-/

@[expose] public section
namespace SFM.BaseField.Execution
open Finset Slab SlabSlack InternalPrice InternalPrice.PilotRoute LiveProgress
open scoped Classical
noncomputable section

variable {α ι σ β Ω W : Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  [Fintype W] [DecidableEq W] {A : Frame D r q Ω} {s : Budget.Scale}
  (E : Execution A s W) (z : Ω)

def setup : Setup α ι W where
  window w := ⟨E.acts z w, E.phase z w⟩
  p := E.p
  d := E.d z
  K := E.K
  pos := (s.positive _).trans_le (E.floor z)
  prob := E.valid
  legal w := {
    distinct := fun I hI => (E.usable z w I hI).1.1
    length := fun I hI => (E.usable z w I hI).2
    floor := fun I hI => ((E.usable z w I hI).1.2.2 _ (E.support z w I hI)).2
  }

structure Shared (o : Ω) : Prop where
  acts : ∀ w, E.acts z w = E.acts o w
  phase : ∀ w, ∀ I ∈ E.acts o w, E.phase z w I = E.phase o w I
  floor : E.d z = E.d o

namespace Shared
variable {E z} {o : Ω} (h : E.Shared z o)
include h

theorem route (w : W) :
    ((E.setup z).window w).route D.A = E.plan.path o w := by
  change paths D.A (E.phase z w) (E.acts z w) = paths D.A (E.phase o w) (E.acts o w)
  rw [h.acts,paths,paths]
  exact List.flatMap_congr fun I hI => congrArg (I.path D.A) (h.phase w I hI)

theorem cost (w : W) :
    ((E.setup z).window w).bill D.A (A.V o).f = E.L o w := by
  change measuredBill D.A _ (E.phase z w) (E.acts z w) = _
  rw [h.acts,L,measuredBill,measuredBill]
  exact congrArg List.sum (List.map_congr_left fun I hI =>
    congrArg (I.cost D.A (A.V o).f) (h.phase w I hI))

theorem scalar :
    (E.setup z).scalar D.A (A.V o).f = E.plan.total o / E.d o := by
  rw [Setup.scalar,Setup.total]
  simp_rw [h.cost]
  exact congrArg (_ / ·) h.floor

theorem reading (ha : ∀ i j, i ≠ j → Disjoint (D.A i) (D.A j))
    (g : Option (Key α ι) → ℝ) :
    ∑ j, ((E.setup z).odds D.A (A.V o).f ha (A.V o).submodular).prob j *
       (E.setup z).reward D.A (A.V o).f g j =
      ∑ i, (E.plan.batches o).weights.prob i * g i := by
  rw [Setup.expectation, h.scalar]
  simp_rw [h.route]
  exact (tariff_payoff D.A (A.V o).f g E.order (E.plan.path o) E.p E.valid
    (E.plan.tariff o) E.nodup E.full).symm

end Shared
end
end SFM.BaseField.Execution
