module

public import SFM.InternalPriceCharges
public import SFM.BaseFieldActivation

/-!
# Combining price charges on disjoint activated windows

A local path in each window contributes its measured length bound
exactly once if that window is activated. No joint activation draw is
required to compute the expected location charges. In particular one
can price the endpoint sampler using marginal probabilities alone.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack
open scoped Classical
noncomputable section

variable {α ι W J K : Type*} [DecidableEq α] [Fintype K]
  (S : K → Site α) (f : Finset α → ℝ) (dist : K → ℝ)

omit [Fintype K] in
theorem visits_append (u v : List K) (k : K) :
    visits (u ++ v) k = visits u k + visits v k := by
  induction u with
  | nil => simp [visits]
  | cons j u ih => simp only [List.cons_append, visits, ih, add_assoc]

/-- Charge for a realized activation pattern. -/
def routeCost (u : List K) := ∑ k, visits u k * (S k).amount f * dist k

theorem routeCost_append (u v : List K) :
    routeCost S f dist (u ++ v) = routeCost S f dist u + routeCost S f dist v := by
  simp only [routeCost, visits_append, add_mul, sum_add_distrib]

theorem total_charge (μ : SlabSlack.Law J) (route : J → List K) :
    ∑ k, charge S f μ route dist k =
      μ.mean fun a => routeCost S f dist (route a) := by
  simp only [charge, flow, SlabSlack.Law.mean, routeCost, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Concatenate the active local paths in any fixed window order. -/
def active (u : List W) (path : W → List K) (a : W → Bool) :=
  u.flatMap fun w => if a w then path w else []

omit [Fintype K] in
theorem visits_active [DecidableEq W] (u : List W) (hu : u.Nodup)
    (path : W → List K) (a : W → Bool) (k : K) :
    visits (active u path a) k =
      ∑ w ∈ u.toFinset, if a w then visits (path w) k else 0 := by
  induction u with
  | nil => simp [active, visits]
  | cons w u ih =>
    rw [List.nodup_cons] at hu
    rw [List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp hu.1)]
    change visits ((if a w then path w else []) ++ active u path a) k = _
    rw [visits_append, ih hu.2]
    cases a w <;> simp [visits]

variable [Fintype W] [DecidableEq W] (u : List W) (path : W → List K)
  (μ : SlabSlack.Law (W → Bool)) (p : W → ℝ)

omit [Fintype K] in
theorem active_flow (hu : u.Nodup) (hall : u.toFinset = univ)
    (hm : ∀ w, (∑ a ∈ μ.support, if a w then μ.prob a else 0) = p w)
    (k : K) :
    flow μ (active u path) k = ∑ w, p w * visits (path w) k := by
  refine Eq.trans ?_ (BaseField.activation_sum μ p hm (fun w => visits (path w) k))
  refine congrArg μ.mean ?_
  funext a
  exact (visits_active u hu path a k).trans (by rw [hall])

theorem active_charge (hu : u.Nodup) (hall : u.toFinset = univ)
    (hm : ∀ w, (∑ a ∈ μ.support, if a w then μ.prob a else 0) = p w) :
    ∑ k, charge S f μ (active u path) dist k =
      ∑ w, p w * routeCost S f dist (path w) := by
  simp only [charge, active_flow u path μ p hu hall hm, routeCost, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Combine any valid local upper estimates. The integrated activation
law only enters through its marginals. -/
theorem active_tariff (hu : u.Nodup) (hall : u.toFinset = univ)
    (hm : ∀ w, (∑ a ∈ μ.support, if a w then μ.prob a else 0) = p w)
    (hf : IsSubmodular f) {d M : ℝ} (hd : 0 < d) (hlen : ∀ k, d ≤ dist k)
    (L : W → ℝ) (hL : ∀ w, routeCost S f dist (path w) ≤ L w)
    (hM : ∑ w, p w * L w ≤ M) :
    Tariff S f μ (active u path) dist d M := by
  refine ⟨hf, hd, hlen, ?_⟩
  rw [active_charge S f dist u path μ p hu hall hm]
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hL w) ?_).trans hM
  rw [← hm w]
  exact sum_nonneg fun a ha => by split; exact μ.nonneg a ha; exact le_rfl

theorem independent_tariff (hu : u.Nodup) (hall : u.toFinset = univ)
    (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1) (hf : IsSubmodular f)
    {d M : ℝ} (hd : 0 < d) (hlen : ∀ k, d ≤ dist k)
    (L : W → ℝ) (hL : ∀ w, routeCost S f dist (path w) ≤ L w)
    (hM : ∑ w, p w * L w ≤ M) :
    Tariff S f (BaseField.activations p hp) (active u path) dist d M :=
  active_tariff S f dist u path _ p hu hall (BaseField.activation_marginal p hp)
    hf hd hlen L hL hM

end
end SFM.InternalPrice
