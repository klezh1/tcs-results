module

public import SFM.LiveProgressRemap
public import SFM.PriceTransportModel
public import SFM.PriceTransportRun

/-!
# Repricing a visit after the atoms have been relabeled

All costs are taken on the same retained row. The operator describing
the transport model can be frozen before the window masks are bought.
The correspondence is stated for a visit, before constructing a frame
or asking for a positive normalization.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset PriceTransport Slab Widths MeasuredSample
open scoped Classical
noncomputable section

variable {α β γ δ ι ι' σ Ω Z : Type}
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ] [LinearOrder δ] [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] [Fintype σ] [Fintype Z]
  {D : Layout γ ι' σ} {r : γ ↪ δ}

structure Evaluates (L : Model α β ℕ ι Z) (d : ι → ι → ℝ) (t : Scale ι')
    (e : ι ≃ ι') (w : Z → ι' → ℝ) (f : Table β) (v : Visit D r) : Prop where
  cost : ∀ i j, Travel.cost d L.radii i j = t.cost (i.map e) (j.map e)
  center : ∀ i, L.center i = D.q (e i)
  fields : ∀ k i, L.live k i = w k (e i)
  price : ∀ i, L.reference f i = v.g (e i)
  table : ∀ U, L.table f U = Competitor.table D.A v.f (U.map e.toEmbedding)

namespace Evaluates
variable {L : Model α β ℕ ι Z} {d : ι → ι → ℝ} {t : Scale ι'}
  {e : ι ≃ ι'} {w : Z → ι' → ℝ} {f : Table β}
  {v : Visit D r} (H : Evaluates L d t e w f v)
include H

omit [Fintype σ] in
theorem transport :
    Transport.W (Travel.cost d L.radii) (balanced (L.reference f)) =
      Transport.W t.cost (balanced v.g) :=
  Relabel.with_dummy e H.cost H.price

omit [Fintype σ] in
theorem integral :
    (∑ k, centeredWidth (L.table f) L.center (L.live k)) =
      ∑ k, centeredWidth (Competitor.table D.A v.f) D.q (w k) :=
  sum_congr rfl fun k _ => Relabel.width e H.table H.center (H.fields k)

omit H in
theorem ceiling {A : Frame D r t Ω} {o : Ω}
    (C : Evaluates L d t e w f (A.V o)) (p : Model.Schedule β) (a : ℝ) :
    L.ceiling p d a f =
      16 * ((p.N:ℝ) + 1) * Model.multiplier α Z p.L p.J * p.B *
        ((2 * Fintype.card (Option (Bool × Z)) * a + 1) * A.T o + 3 * A.integral w o) := by
  rw [Model.ceiling,PriceTransport.Mesh.target,C.transport,C.integral]
  rfl

end Evaluates
end
end SFM.LiveProgress
