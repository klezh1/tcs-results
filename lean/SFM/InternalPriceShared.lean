module

public import SFM.InternalPriceCorrection

/-!
# Using one public comparison list throughout the retained support

The list and the selected phase of each occurrence are constant. Only
its measured cost and prices vary with the input.
-/

@[expose] public section
namespace SFM.BaseField.Execution
open Finset Slab SlabSlack Interleave InternalPrice LiveProgress Competitor PriceTransport
open scoped Classical
noncomputable section

variable {α ι W σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ] [Fintype W]
  [DecidableEq α] [DecidableEq ι] [DecidableEq W] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {s : Budget.Scale} {V : Frame D r t Ω} (H : Execution V s W)
  (z o : Ω) {a : ℤ} (hb : H.plan.Payment a) (hs : H.Shared z o)

include hs hb in
theorem shared_budget (ho : o ∈ V.ν.support) :
    ∑ w, H.p w * measuredBill D.A (V.V o).f (H.phase z w) (H.acts z w) ≤ s.p a * V.B o := by
  refine le_trans (le_of_eq ?_) (hb o ho)
  exact sum_congr rfl fun w _ => congrArg (H.p w * ·) (hs.cost w)

include hs in
theorem shared_correction (h : V.Positive) (i : Option ι) :
    ((H.plan.setting hb).family h).repPrice o i - balanced (V.V o).g i =
      ∑ w, H.p w * ((H.acts z w).map fun I =>
        Pass.coordinate D.A I.pre some (V.V o).f I.newOrder i -
          Pass.coordinate D.A I.pre some (V.V o).f I.old i).sum := by
  simp_rw [hs.acts]
  exact H.correction o hb h i

end
end SFM.BaseField.Execution
