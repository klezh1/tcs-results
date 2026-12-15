module

public import SFM.InternalPriceSwap

/-!
# The internal exchange signal

An outer experiment selects a location and a scalar. Conditional on
that location, sample the two individual labels using the sign bases
at just the four local predecessors. Keep the outer location in the
record even when its mass is zero. Only the final vector is restricted
to the treated coordinates.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack Interleave

noncomputable section
variable {α ι σ β Ω J K : Type*} [Fintype α] [DecidableEq α] [Fintype K] [LinearOrder β]
  (r : α ↪ β) {f : Finset α → ℝ}

structure Batch (α K : Type*) [DecidableEq α] [Fintype K] where
  sites : K → Site α
  weights : Weights K
  scalar : K → ℝ

abbrev Exchange (K α : Type*) := Option (K × Option (α × α))

namespace Batch

variable (B : Batch α K)

/-- Expected signed exchange price from the outer experiment, prior
to drawing the endpoints. -/
def mean (f : Finset α → ℝ) (x : α) :=
  ∑ j, B.weights.mass j *
    ((B.sites j).change r f x / (B.sites j).amount f * B.scalar j)

def joint (f : Finset α → ℝ) (a : K × α × α) :=
  B.weights.mass a.1 * (B.sites a.1).probability r f a.2

omit [Fintype α] in
theorem joint_nn (hf : IsSubmodular f) (a : K × α × α) : 0 ≤ B.joint r f a :=
  mul_nonneg (B.weights.nn _) ((B.sites _).probability_nn r hf _)

theorem joint_bound (hf : IsSubmodular f) : (∑ a, B.joint r f a) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ B.weights.bound
  refine sum_le_sum fun j _ => ?_
  simp only [joint, ← mul_sum]
  exact mul_le_of_le_one_right (B.weights.nn _) ((B.sites j).endpoints r f hf).bound

theorem mean_eq (hf : IsSubmodular f) (x : α) :
    B.mean r f x = ∑ a : K × α × α, B.joint r f a *
      signedPair a.2.1 a.2.2 (B.scalar a.1) x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp only [joint, mul_assoc, ← mul_sum, Site.expectation r _ hf]

/-- The same lifted sampler proves the signed representation needed in
the pointwise norm estimate. Neither atom size nor the number of locations
multiplies the cap. -/
theorem signed (hf : IsSubmodular f) {c : ℝ} (hc : ∀ j, |B.scalar j| ≤ c) :
    SignedMean (B.mean r f) c := by
  let e := (Fintype.equivFin (K × α × α)).symm
  refine ⟨Fintype.card (K × α × α), fun t => B.joint r f (e t), fun t => (e t).2.1,
    fun t => (e t).2.2, fun t => B.scalar (e t).1,
    fun _ => B.joint_nn r hf _, (e.sum_comp (B.joint r f)).le.trans (B.joint_bound r hf),
    fun _ => hc _, ?_⟩
  funext x
  rw [B.mean_eq r hf]
  exact (e.sum_comp (fun a => B.joint r f a *
    signedPair a.2.1 a.2.2 (B.scalar a.1) x)).symm

def prob (f : Finset α → ℝ) (hf : IsSubmodular f) : Exchange K α → ℝ
  | none => B.weights.prob none
  | some (j, z) => B.weights.mass j * ((B.sites j).endpoints r f hf).prob z

theorem prob_nn (hf : IsSubmodular f) (a : Exchange K α) : 0 ≤ B.prob r f hf a := by
  rcases a with _ | ⟨j, z⟩
  · exact B.weights.prob_nn none
  · exact mul_nonneg (B.weights.nn _) (Weights.prob_nn _ _)

theorem prob_sum (hf : IsSubmodular f) : ∑ a, B.prob r f hf a = 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [prob, ← mul_sum, Weights.prob_sum, mul_one]
  simp only [Weights.prob, sub_add_cancel]

/-- A null selection at either stage returns the zero vector. -/
def price (S : Finset α) : Exchange K α → α → ℝ
  | some (j, some (x, y)) => fun i => if i ∈ S then signedPair x y (B.scalar j) i else 0
  | _ => fun _ => 0

theorem price_bound {c : ℝ} (hc : 0 ≤ c) (hcap : ∀ j, |B.scalar j| ≤ c)
    (S : Finset α) (a : Exchange K α) : Slab.norm (B.price S a) univ ≤ 2 * c := by
  rcases a with _ | ⟨j, _ | ⟨x, y⟩⟩
  · simpa [Slab.norm, price] using hc
  · simpa [Slab.norm, price] using hc
  calc
    _ ≤ Slab.norm (signedPair x y (B.scalar j)) univ := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [price, hi, ↓reduceIte, le_refl]
      · simp only [price, hi, ↓reduceIte, abs_zero, abs_nonneg]
    _ ≤ 2 * c := (signedPair_norm _ _ _).trans (mul_le_mul_of_nonneg_left (hcap j) two_pos.le)

theorem sample_mean (hf : IsSubmodular f) (S : Finset α) (x : α) :
    (∑ a, B.prob r f hf a * B.price S a x) = if x ∈ S then B.mean r f x else 0 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, B.mean_eq r hf, Fintype.sum_prod_type]
  by_cases hx : x ∈ S <;>
    simp only [Fintype.sum_option, price, prob, hx, ↓reduceIte, Weights.prob,
      Site.endpoints, joint, mul_zero, zero_add, sum_const_zero]

end Batch

variable [Fintype ι] [Fintype σ] [DecidableEq ι]
  {D : Layout α ι σ} {q : Scale ι}
  (H : Family D r q Ω J) (B : Ω → Batch α K)

variable {r} in
def exchange (H : Family D r q Ω J) (B : Ω → Batch α K) :
    Draw H.ν α (Exchange K α) where
  prob o := (B o).prob r (H.V o).f (H.V o).submodular
  nonneg o _ := (B o).prob_nn r (H.V o).submodular
  total o _ := (B o).prob_sum r (H.V o).submodular
  price o := (B o).price D.treated

/-- The expectation hypothesis describes only the outer sampler on
locations. The inner endpoint choices and the restriction to the surviving
slabs are consequences of the preceding lemmas. -/
theorem exchange_spec (hm : ∀ o ∈ H.ν.support,
    (B o).mean r (H.V o).f = H.μ.vector (H.b o) - (H.V o).b)
    (hc : ∀ o ∈ H.ν.support, ∀ j, |(B o).scalar j| ≤ H.R * H.B o) :
    (exchange H B).Spec H.θ H.changePrice (priceCap H) where
  exactMean o ho := by
    funext i
    unfold Draw.mean exchange Family.changePrice
    simp only [(B o).sample_mean r (H.V o).submodular, hm o ho, Pi.sub_apply]
  bound o ho j _ := ((B o).price_bound (mul_nonneg H.R_nonneg (H.nonneg o ho))
    (hc o ho) D.treated j).trans ((le_add_of_nonneg_left
      (mul_nonneg two_pos.le (H.V o).total_nonneg)).trans (measured_cap H o ho))

end
end SFM.InternalPrice
