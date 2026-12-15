module

public import SFM.PriceTransportBisect
public import SFM.PriceTransportCount

/-!
# Sampling the strict count-sort correction from cumulative prices

The source order is already count-sorted within each score tie.
For every occupied count, sample a positive or negative endpoint
by bisection of two monotone cumulative weights. All outcomes use
the same absolute scalar cap, including across counts.
-/

@[expose] public section
namespace SFM.PriceTransport.CountMotion

open Finset MeasuredSample CountSort SignBase
open scoped Classical
noncomputable section

variable {α ι β κ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder β]
  (r : ι ↪ β) (k : ι → ℕ) (G : Table α → Table ι)

abbrev Mark (ι : Type) := Option (ι × Bool)

def names := (univ.image k) ×ˢ (univ : Finset Bool)

def cumulative (z : ℕ × Bool) (P : Finset ι) (f : Table α) :=
  let y := greedyOn r (G f) univ
  if z.2 then right (G f) y k z.1 P else left (G f) y k z.1 P

def weight (z : ℕ × Bool) (i : ι) (f : Table α) :=
  jump (fun P => cumulative r k G z P f) r i

def budget (z : ℕ × Bool) (f : Table α) := ∑ i, weight r k G z i f

def cap (f : Table α) := ∑ z ∈ names k, budget r k G z f

def child (z : ℕ × Bool) : Goal α (Mark ι) :=
  Choice.select univ (weight r k G z) (fun i _ g => g (some (i,z.2))) (fun _ g => g none)

def draw : Goal α (Mark ι) :=
  Choice.select (names k) (budget r k G) (child r k G) (fun _ g => g none)

theorem weight_nonneg {f : Table α} (hf : IsSubmodular (G f)) (z : ℕ × Bool) (i : ι) :
    0 ≤ weight r k G z i f := by
  have h := increments hf r k z.1 i
  rcases z with ⟨c,_|_⟩
  · exact h.1
  · exact h.2.1

theorem budget_nonneg {f : Table α} (hf : IsSubmodular (G f)) (z : ℕ × Bool) :
    0 ≤ budget r k G z f := sum_nonneg fun i _ => weight_nonneg r k G hf z i

theorem cap_nonneg {f : Table α} (hf : IsSubmodular (G f)) : 0 ≤ cap r k G f :=
  sum_nonneg fun z _ => budget_nonneg r k G hf z

theorem prefix_sum (z : ℕ × Bool) (P : Finset ι) (hp : Bisect.Prefix r P) (f : Table α)
    (he : G f ∅ = 0) : ∑ i ∈ P, weight r k G z i f = cumulative r k G z P f := by
  have h := initial he (greedyOn r (G f) univ) k z.1
  refine (jump_sum (fun S => cumulative r k G z S f) r P hp).trans ?_
  have hz : cumulative r k G z ∅ f = 0 := by
    simp only [cumulative,h.1,h.2,ite_self]
  rw [hz,sub_zero]

theorem budget_eq (z : ℕ × Bool) (f : Table α) (he : G f ∅ = 0) :
    budget r k G z f = cumulative r k G z univ f :=
  prefix_sum r k G z _ (fun _ _ _ _ => mem_univ _) f he

theorem cap_le [Fintype κ] (M : κ → Finset ι) {f : Table α}
    (hf : IsSubmodular (G f)) (he : G f ∅ = 0) :
    cap r (count M) G f ≤ 2 * energy M (G f) (greedyOn r (G f) univ) := by
  rw [cap,names,sum_product]
  simp only [Fintype.sum_bool, fun z => budget_eq r (count M) G z f he, cumulative,
    Bool.false_eq_true, ↓reduceIte]
  simpa only [add_comm] using occupied_cost M r hf he

omit [Fintype ι] in
def eval (i : ι) : Mark ι → ℝ
  | none => 0
  | some (j,b) => if i = j then (if b then 1 else -1) else 0

theorem child_mean {f : Table α} (hf : IsSubmodular (G f)) (i : ι) (z : ℕ × Bool) :
    budget r k G z f * child r k G z f (eval i) =
      weight r k G z i f * (if z.2 then 1 else -1) := by
  refine (Choice.scaled f _ (S := univ) (v := fun j _ g => g (some (j,z.2)))
    (fallback := fun _ g => g none) (fun j _ => weight_nonneg r k G hf z j)).trans ?_
  simp [eval, mul_ite]

/-- Positive marks mean +cap and negative marks mean -cap. This is
the original price minus the count-sorted price, as needed for
reversing the count sort in the absolute-price calculation. -/
theorem exact_mean {f : Table α} (hf : IsSubmodular (G f)) (i : ι) :
    cap r k G f * draw r k G f (eval i) =
      greedyOn r (G f) univ i - greedyOn (sorted r k) (G f) univ i := by
  refine (Choice.scaled f (eval i) (v := child r k G) (S := names k)
    (fallback := fun _ g => g none) (fun z _ => budget_nonneg r k G hf z)).trans ?_
  simp_rw [child_mean r k G hf i]
  rw [names,sum_product]
  have h := change hf r k (univ.image k) (fun i => mem_image_of_mem k (mem_univ i)) i
  refine Eq.trans ?_ ((congrArg Neg.neg h).trans (neg_sub _ _))
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [Fintype.sum_bool, weight, cumulative, Bool.false_eq_true,
    ↓reduceIte, mul_one, mul_neg, neg_sub]
  rw [sub_eq_add_neg]

end
end SFM.PriceTransport.CountMotion
