module

public import SFM.PriorPart

/-!
# Fixing comparison draws separately at each observed sign vector

Only a weighted alarm bound is needed under a given prior. Minimize
the weight of the alarm separately in each cell of the public reply.
The weight of a cell is never divided out. This also handles impossible
replies and cells on which no row remains eligible.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset
open scoped Classical
noncomputable section

namespace Select

variable {ι R W Z : Type} [Fintype ι] (ν : Resample.Law ι)

def risk (S : Finset ι) (a : ι → Prop) :=
  ∑ i ∈ S, ν.p i * (if a i then 1 else 0)

theorem pick (S : Finset ι) (μ : SlabSlack.Law W)
    (bad : W → ι → Prop) (δ : ℝ)
    (h : ∀ i ∈ S, 0 < ν.p i → μ.mean (fun w => if bad w i then 1 else 0) ≤ δ) :
    ∃ w ∈ μ.support, risk ν S (bad w) ≤ ∑ i ∈ S, ν.p i * δ := by
  have hs : μ.support.Nonempty := by
    by_contra he
    have hm := μ.mass
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hm
    exact zero_ne_one hm
  obtain ⟨w,hw,he⟩ := exists_min_image μ.support (fun x => risk ν S (bad x)) hs
  refine ⟨w, hw, ?_⟩
  have hmin : risk ν S (bad w) ≤ μ.mean (fun x => risk ν S (bad x)) :=
    (μ.mean_const _).symm.trans_le (μ.mono he)
  refine hmin.trans ?_
  simp only [SlabSlack.Law.mean,risk,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  simp_rw [mul_left_comm (μ.prob _) (ν.p i),← mul_sum]
  rcases (ν.nonneg i).eq_or_lt with e|e
  · rw [←e,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h _ hi e) e.le

def cell (r : ι → R) (y : R) := univ.filter fun i => r i = y

theorem same {r : ι → R} {y : R} {i : ι} (hi : i ∈ cell r y) : r i = y :=
  (mem_filter.mp hi).2

theorem whole [Fintype R] (r : ι → R) (δ : ℝ) (bad : R → ι → Prop)
    (h : ∀ y, risk ν (cell r y) (bad y) ≤ ∑ i ∈ cell r y, ν.p i * δ) :
    (∑ i, ν.p i * (if bad (r i) i then 1 else 0)) ≤ δ := by
  have htotal : (∑ i, ν.p i * δ) = δ := by rw [← sum_mul,ν.total,one_mul]
  apply le_trans _ htotal.le
  have hm : ∀ i ∈ (univ : Finset ι), r i ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm (fun i => ν.p i * δ)]
  refine sum_le_sum fun y _ => le_trans ?_ (h y)
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

end Select
end
end SFM.Prior.Control
