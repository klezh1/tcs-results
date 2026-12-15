module

public import SFM.InternalPricePadding
public import SFM.LiveProgressLinear

/-!
# A catalog entry obtained from the physical window ledgers

The inserted block may lie strictly inside the rearranged window. Its
predecessor sets include the unaffected prefix and the rearranged
part before the block, even on overlapping activation histories.
-/

@[expose] public section
namespace SFM.BaseField.Padding
open Finset Slab Interleave InternalPrice LiveProgress PressureAssembly
open scoped Classical
noncomputable section

variable {α ι W σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [Fintype W] [DecidableEq W] [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {s : Budget.Scale}
  {E : W → List ι} {P : W → Finset α}
  (U : Padding D.A E P D.order) (V : Frame D r t Ω)
  (H : Booked D.A E P s)

def entry (B : V.Windows W) (v : W → List ι) (left right : W → List (List ι))
    (hp : H.p = B.prob)
    {a : ℤ} (pay : (U.execute V H).plan.Payment a)
    (he : ∀ w, ∃ x y : List ι,
      H.newOrder w = x ++ inserted (v w) (left w) (right w) ++ y ∧
      P w ∪ cover D.A x = B.pre w) :
    (Frame.Card.mk B v left right).Entry := by
  refine Frame.Card.linear B v left right (U.execute V H).plan hp pay ?_
  intro o _ w _
  obtain ⟨x,y,hx,hy⟩ := he w
  refine ⟨U.pre w ++ x,y ++ U.post w,?_,?_⟩
  · change padded U.pre H.newOrder U.post w = _
    simp only [padded,hx,List.append_assoc]
  · change Pieces.start D.A (padded U.pre E U.post) U.ls w ∪ cover D.A (U.pre w ++ x) = _
    rw [cover_append,← union_assoc,← U.at_start,hy]

end
end SFM.BaseField.Padding
