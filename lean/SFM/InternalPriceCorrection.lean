module

public import SFM.InternalPriceQuotient
public import SFM.InternalPriceActivatedLedger

/-!
# Exact mean required for the signed exterior correction

One draw for each physical instruction is oriented from the old order
to the new order. With the marginal activation weights these add to the
change of the quotient price, including its dummy coordinate.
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

theorem correction (o : Ω) {a : ℤ} (hb : H.plan.Payment a) (h : V.Positive)
    (i : Option ι) :
    ((H.plan.setting hb).family h).repPrice o i - balanced (V.V o).g i =
      ∑ w, H.p w * ((H.acts o w).map fun I =>
        Pass.coordinate D.A I.pre some (V.V o).f I.newOrder i -
          Pass.coordinate D.A I.pre some (V.V o).f I.old i).sum := by
  let F := price D.A (V.V o).f (fun j => if i = some j then 1 else 0)
  refine Eq.trans ?_ (H.scan_change F o)
  change balanced (totals D.A (H.plan.μ.vector (H.plan.prices o))) i -
    balanced (totals D.A (V.V o).b) i = _
  rw [mean_balanced]
  have he (μ : SlabSlack.Law (W → Bool)) (f : (W → Bool) → ℝ) (c : ℝ) :
      μ.mean f - c = μ.mean (fun j => f j - c) := by
    simp only [SlabSlack.Law.mean,mul_sub,sum_sub_distrib,← sum_mul,μ.mass,one_mul]
  rw [he]
  refine congrArg H.plan.μ.mean ?_
  funext j
  rw [lifted_coordinate D.A r (V.V o).submodular
    (partition_of_perm D (H.plan.perm o j)) (H.plan.lift o j),
    lifted_coordinate D.A r (V.V o).submodular (partition_of_perm D (.refl _)) (V.V o).lift,
    add_sub_add_right_eq_sub]
  rfl

end
end SFM.BaseField.Execution
