module

public import SFM.InternalPriceSetting

/-!
# Order loss from the same local exchanges as the price sample

Linearity in the changed prices permits an exact split over activated
windows. Local order-loss estimates are charged at their actual scores,
before the coarser scale bound used for the exchange sampler.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack LiveProgress BaseField Competitor Transport
open scoped Classical
noncomputable section

variable {α ι σ β Ω K W : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  [Fintype K] [Fintype W] [DecidableEq W]
  {A : Frame D r q Ω} {s : Budget.Scale}

namespace RoutePlan

variable (P : RoutePlan A s K W)

/-- Change in the supporting hyperplane, with the sign of a loss. -/
def pathLoss (o : Ω) (l : List K) :=
  -∑ i, D.q i * ∑ x ∈ D.A i, ∑ k, visits l k * (P.sites o k).change r (A.V o).f x

theorem pathLoss_append (o : Ω) (u v : List K) :
    P.pathLoss o (u ++ v) = P.pathLoss o u + P.pathLoss o v := by
  simp only [pathLoss, visits_append, add_mul, sum_add_distrib, mul_add, neg_add]

theorem pathLoss_active (o : Ω) (a : W → Bool) {l : List W} (hl : l.Nodup) :
    P.pathLoss o (active l (P.path o) a) =
      ∑ w ∈ l.toFinset, if a w then P.pathLoss o (P.path o w) else 0 := by
  induction l with
  | nil => simp [active, pathLoss, visits]
  | cons w l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp hl.1)]
    change P.pathLoss o ((if a w then P.path o w else []) ++ active l (P.path o) a) = _
    rw [pathLoss_append, ih hl.2]
    cases a w <;> simp [pathLoss, visits]

theorem loss_eq (o : Ω) (a : W → Bool) :
    orderLoss (A.V o) (P.prices o a) =
      ∑ w, if a w then P.pathLoss o (P.path o w) else 0 := by
  have he := P.pathLoss_active o a P.nodup
  rw [P.full] at he
  rw [← he]
  change _ = P.pathLoss o (P.route o a)
  unfold pathLoss
  have hm (x : α) : ∑ k, visits (P.route o a) k * (P.sites o k).change r (A.V o).f x =
      P.prices o a x - (A.V o).b x := by
    rw [telescope D.A r (A.V o).f (P.routed o a),
      coordinate_eq r D (.refl _) (A.V o).lift]
    rfl
  rw [orderLoss, loss, reference_score]
  simp only [hm, sum_sub_distrib, mul_sub, neg_sub]
  rfl

theorem average_loss (o : Ω) :
    P.μ.mean (fun a => orderLoss (A.V o) (P.prices o a)) =
      ∑ w, P.p w * P.pathLoss o (P.path o w) := by
  simp_rw [P.loss_eq]
  exact activation_sum P.μ P.p (activation_marginal P.p P.valid)
    (fun w => P.pathLoss o (P.path o w))

/-- Input to the order component of the live exposure estimate.
The bound on each path is needed only for that window's own ordering. -/
theorem orders (hb : P.MeasuredBound)
    (M J a : Ω → W → ℝ) (C U : Ω → ℝ) {L : ℝ}
    (hs : ∀ o ∈ A.ν.support,
      Scores s P.p (M o) (P.L o) (J o) (a o) (C o) (U o) (A.B o))
    (hL : ∀ o ∈ A.ν.support, 8 * C o * U o ≤ L)
    (hM : ∀ o ∈ A.ν.support, ∀ w, P.pathLoss o (P.path o w) ≤ M o w)
    (o : Ω) (ho : o ∈ A.ν.support) :
    (P.setting hb).μ.mean (fun j => orderLoss (A.V o) ((P.setting hb).b o j)) ≤ L * A.B o := by
  have H := hs o ho
  change P.μ.mean (fun j => orderLoss (A.V o) (P.prices o j)) ≤ _
  rw [average_loss]
  calc
    _ ≤ ∑ w, 8 * C o * J o w := by
      refine sum_le_sum fun w _ => le_trans ?_ (H.score w)
      exact mul_le_mul_of_nonneg_left ((hM o ho w).trans (le_add_of_nonneg_right
        (div_nonneg (H.charge w) (H.mesh w).1.le))) (H.act w).1
    _ = 8 * C o * ∑ w, J o w := (mul_sum _ _ _).symm
    _ ≤ 8 * C o * (U o * A.B o) := mul_le_mul_of_nonneg_left H.disjoint
      (mul_nonneg (by norm_num) H.rate)
    _ ≤ L * A.B o := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hL o ho) H.cost

end RoutePlan

end
end SFM.InternalPrice
