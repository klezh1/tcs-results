module

public import SFM.PriceTransportCountMotion
public import SFM.MeasuredSamplePaths
public import SFM.BucketCorrection

/-!
# Recovering finite laws from measured policies

An implemented finite output law has nonnegative probabilities and
reconstructs every expected payoff, even when its policy uses hidden
internal paths. The ingredients are only the policy evaluation
equations and the normalization of each ratio coin.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset Kernels PolicyTrace FiniteMenu.Simulation MeasuredSample
open scoped Classical
noncomputable section

section Policy
variable {Q I J Y Z : Type} [Fintype Q] {h : List Q} {q b : ℕ}
    (M : Menu Q I J) (x : Q → ℝ)

theorem payoff_const (c : ℝ) (p : MeasuredSample.Tree M Y h q b) :
    payoff M x (fun _ => c) p = c := by
  induction p with
  | output => rfl
  | query _ _ ih => exact ih _
  | signal _ _ ih => rw [payoff, mix, ih, ih]; ring

theorem payoff_distribution [Fintype Z] (a : Y → Z) (g : Z → ℝ)
    (p : MeasuredSample.Tree M Y h q b) :
    (∑ z, payoff M x (fun y => if a y = z then 1 else 0) p * g z) =
      payoff M x (fun y => g (a y)) p := by
  induction p with
  | output y => simp [payoff]
  | query _ _ ih => exact ih _
  | signal _ _ ih =>
    simp only [payoff, mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    rw [ih,ih]

end Policy

variable {α Y : Type}

def probability (v : Goal α Y) (f : Table α) (y : Y) :=
  v f (fun z => if z = y then 1 else 0)

structure Realized [Fintype Y] (v : Goal α Y) (f : Table α) : Prop where
  nn : ∀ y, 0 ≤ probability v f y
  sum : ∑ y, probability v f y = 1
  law : ∀ g : Y → ℝ, ∑ y, probability v f y * g y = v f g

theorem realized [Fintype α] [DecidableEq α] [Fintype Y]
    {h : History α} {q : ℕ} {D : Decoder α Y} {v : Goal α Y}
    (hv : Compiles h q D v) {f : Table α} (hf : IsSubmodular f) :
    Realized v f := by
  obtain ⟨F,_,hc⟩ := hv
  obtain ⟨p,_,hp⟩ := hc F (Subset.refl _) h (List.Subset.refl _)
  let M := FiniteMenu.menu F
  let t := p (FiniteMenu.observe F f h)
  have he (y : Y) : probability v f y =
      payoff M f (fun c => if D.eval f c = y then 1 else 0) t :=
    (hp f hf _).symm
  have hl (g : Y → ℝ) : ∑ y, probability v f y * g y = v f g := by
    simp_rw [he]
    exact (payoff_distribution M f (D.eval f) g t).trans (hp f hf g)
  refine ⟨fun y => ?_, ?_, hl⟩
  · rw [he]
    exact payoff_nonneg M f (fun _ => by split <;> simp) _
  · simpa only [mul_one] using (hl (fun _ => 1)).trans
      ((hp f hf (fun _ => 1)).symm.trans (payoff_const M f 1 t))

namespace Realized
variable [Fintype Y] {v : Goal α Y} {f : Table α}

theorem scale (hv : Realized v f) (a : ℝ) (g : Y → ℝ) :
    v f (fun y => a * g y) = a * v f g := by
  rw [← hv.law, ← hv.law g, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem add (hv : Realized v f) (g k : Y → ℝ) :
    v f (fun y => g y + k y) = v f g + v f k := by
  rw [← hv.law, ← hv.law g, ← hv.law k]
  simp only [mul_add, sum_add_distrib]

theorem sub (hv : Realized v f) (g k : Y → ℝ) :
    v f (fun y => g y - k y) = v f g - v f k := by
  rw [← hv.law, ← hv.law g, ← hv.law k]
  simp only [mul_sub, sum_sub_distrib]

theorem const (hv : Realized v f) (c : ℝ) : v f (fun _ => c) = c := by
  rw [← hv.law, ← sum_mul, hv.sum, one_mul]

end Realized

namespace CountMotion
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [LinearOrder β]

omit [Fintype ι] in
theorem value_eq (x : ℝ) (i : ι) :
    Bucket.value x i = fun z => x * eval i z := by
  funext z
  rcases z with _|⟨j,b⟩
  · simp [eval,Bucket.value]
  · simp [eval,Bucket.value,eq_comm,mul_ite]

theorem exact_value (r : ι ↪ β) (k : ι → ℕ) (G : Table α → Table ι)
    {f : Table α} (hf : IsSubmodular (G f)) (hv : Realized (draw r k G) f) (i : ι) :
    draw r k G f (Bucket.value (cap r k G f) i) =
      SignBase.greedyOn r (G f) univ i - SignBase.greedyOn (CountSort.sorted r k) (G f) univ i := by
  rw [value_eq, hv.scale, exact_mean _ _ _ hf]

end CountMotion
end
end SFM.PriceTransport
