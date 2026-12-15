module

public import SFM.InternalPriceDraw

/-!
# The reference price signal

The first coin selects a slab. The second selects a signed coordinate
only after the slab has been read and the discard test applied. Both
failure outcomes return zero, but the second retains the selected slab.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack Posterior

noncomputable section

variable {K α ι σ β Ω J : Type*}

/-- Assign the unused mass to a separate zero return. -/
structure Weights (K : Type*) [Fintype K] where
  mass : K → ℝ
  nn : ∀ k, 0 ≤ mass k
  bound : ∑ k, mass k ≤ 1

namespace Weights

variable [Fintype K] (w : Weights K)

def prob : Option K → ℝ
  | none => 1 - ∑ k, w.mass k
  | some k => w.mass k

theorem prob_nn (a : Option K) : 0 ≤ w.prob a := by
  cases a with
  | none => exact sub_nonneg.mpr w.bound
  | some k => exact w.nn k

theorem prob_sum : ∑ a, w.prob a = 1 := by
  rw [Fintype.sum_option]
  simp only [prob, sub_add_cancel]

end Weights

variable [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {s : Scale ι}

def slabWeights (v : Visit D r) : Weights σ where
  mass := v.slabProb
  nn := v.slabProb_nonneg
  bound := v.slabProb_sum

def coordWeights (v : Visit D r) (z : σ) : Weights α where
  mass x := if x ∈ D.region z then v.coordProb z x else 0
  nn x := by
    split
    · exact v.coordProb_nonneg _ _
    · exact le_rfl
  bound := by
    rw [sum_ite_mem, univ_inter]
    exact v.coordProb_sum z

abbrev Reference (σ α : Type*) := Option (σ × Option α)

def refProb (v : Visit D r) : Reference σ α → ℝ
  | none => (slabWeights v).prob none
  | some (z, i) => v.slabProb z * (coordWeights v z).prob i

def refPrice (v : Visit D r) : Reference σ α → α → ℝ
  | some (_, some i) => fun x => if x = i then v.returned i else 0
  | _ => fun _ => 0

theorem refProb_nn (v : Visit D r) (a : Reference σ α) : 0 ≤ refProb v a := by
  rcases a with _ | ⟨z, i⟩
  · exact (slabWeights v).prob_nn none
  · exact mul_nonneg (v.slabProb_nonneg z) ((coordWeights v z).prob_nn i)

theorem refProb_sum (v : Visit D r) : ∑ a, refProb v a = 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [refProb, ← mul_sum, Weights.prob_sum, mul_one]
  simpa only [Fintype.sum_option, Weights.prob, slabWeights] using (slabWeights v).prob_sum

theorem refPrice_cap (v : Visit D r) (a : Reference σ α) :
    Slab.norm (refPrice v a) univ ≤ 2 * v.total := by
  rcases a with _ | ⟨z, _ | i⟩
  · simpa [Slab.norm, refPrice] using v.total_nonneg
  · simpa [Slab.norm, refPrice] using v.total_nonneg
  · simp only [Slab.norm, refPrice, apply_ite abs, abs_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, v.returned_abs, le_refl]

theorem refPrice_mean (v : Visit D r) (x : α) :
    (∑ a, refProb v a * refPrice v a x) =
      ∑ z : σ, if 2 * v.allowance z < Slab.norm v.b (D.region z) then 0
        else if x ∈ D.region z then v.b x else 0 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [refPrice, mul_zero, zero_add, Fintype.sum_option, refProb, Weights.prob,
    mul_ite, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun z _ => ?_
  by_cases hx : x ∈ D.region z
  · by_cases hz : 2 * v.allowance z < Slab.norm v.b (D.region z)
    · simp [Visit.coordProb, coordWeights, hz]
    · simpa only [coordWeights, hx, hz, ↓reduceIte, mul_assoc] using v.sampled_coordinate z hx hz
  · simp [coordWeights, hx]

variable (H : Family D r s Ω J)

/-- The public outcomes distinguish an empty draw from a sampled slab
which returns zero. The two-stage probabilities include the discard test. -/
def reference : Draw H.ν α (Reference σ α) where
  prob o := refProb (H.V o)
  nonneg o _ := refProb_nn (H.V o)
  total o _ := refProb_sum (H.V o)
  price o := refPrice (H.V o)

def priceCap := 2 * slabFactor D s H.R

theorem priceCap_nonneg : 0 ≤ priceCap H := by
  have hg := s.g₀_pos
  have hw := s.w_pos
  have hr := H.R_nonneg
  unfold priceCap slabFactor
  positivity

theorem measured_cap (o : Ω) (ho : o ∈ H.ν.support) :
    2 * (H.V o).total + 2 * (H.R * H.B o) ≤ priceCap H * H.θ o := by
  have h := measured_slab_bound (H.V o) s (H.nonneg o ho) (H.calibrated o ho) H.R_nonneg
  unfold priceCap Family.θ
  linarith only [h, mul_nonneg H.R_nonneg (H.nonneg o ho)]

theorem reference_spec : (reference H).Spec H.θ H.keptPrice (priceCap H) where
  exactMean o _ := funext (refPrice_mean (H.V o))
  bound o ho j _ := (refPrice_cap (H.V o) j).trans
    ((le_add_of_nonneg_right (mul_nonneg two_pos.le (mul_nonneg H.R_nonneg (H.nonneg o ho)))).trans
      (measured_cap H o ho))

end
end SFM.InternalPrice
