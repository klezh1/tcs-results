module

public import SFM.InternalPricePath

/-!
# From capped exchange charges to the outer price law

Each adjacent location has a positive length. Charge the true
four-corner mass times that length on every traversal of the location.
Selecting proportionally to this charge, with unused probability sent
to a null outcome, yields the claimed signed and lifted laws. This
argument covers zero total cap, zero-mass cells and repeated locations.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack
open scoped Classical
noncomputable section

variable {α ι σ β J K : Type*} [DecidableEq α] [Fintype K]
  (S : K → Site α) (f : Finset α → ℝ) (μ : SlabSlack.Law J)
  (route : J → List K) (dist : K → ℝ)

omit [Fintype K] in
theorem flow_nonneg (k : K) : 0 ≤ flow μ route k :=
  sum_nonneg fun _ hj => mul_nonneg (μ.nonneg _ hj) (visits_nn _ _)

/-- True charge before division by the measured upper bound. -/
def charge (k : K) := flow μ route k * (S k).amount f * dist k

/-- The outer distribution is determined by distances, ordinary
four-corner masses, and a total upper estimate. It does not look at
the individual sign bases within an atom. -/
structure Tariff (d M : ℝ) : Prop where
  submodular : IsSubmodular f
  positive : 0 < d
  length : ∀ k, d ≤ dist k
  bound : ∑ k, charge S f μ route dist k ≤ M

variable {S f μ route dist} {d M : ℝ}

namespace Tariff

variable (h : Tariff S f μ route dist d M)
include h

theorem dist_pos (k : K) : 0 < dist k := h.positive.trans_le (h.length k)

theorem nonneg (k : K) : 0 ≤ charge S f μ route dist k :=
  mul_nonneg (mul_nonneg (flow_nonneg _ _ _) ((S k).amount_nn h.submodular))
    (h.dist_pos k).le

theorem cap : 0 ≤ M := (sum_nonneg fun k _ => h.nonneg k).trans h.bound

theorem single (k : K) : charge S f μ route dist k ≤ M :=
  (single_le_sum (f := charge S f μ route dist) (fun i _ => h.nonneg i) (mem_univ k)).trans
    h.bound

def batch : Batch α K where
  sites := S
  weights := {
    mass := fun k => charge S f μ route dist k / M
    nn := fun k => div_nonneg (h.nonneg k) h.cap
    bound := by
      rw [← sum_div]
      rcases h.cap.eq_or_lt with hz|hp
      · rw [← hz, div_zero]
        exact zero_le_one
      exact (div_le_iff₀ hp).mpr (by rw [one_mul]; exact h.bound)
  }
  scalar k := M / dist k

theorem scalar (k : K) : |h.batch.scalar k| ≤ M / d := by
  change |M / dist k| ≤ M / d
  rw [abs_of_nonneg (div_nonneg h.cap (h.dist_pos k).le)]
  exact div_le_div_of_nonneg_left h.cap h.positive (h.length k)

theorem balance : Balanced h.batch f μ route := by
  intro k
  change charge S f μ route dist k / M * (M / dist k) = flow μ route k * (S k).amount f
  have hd := (h.dist_pos k).ne'
  rcases h.cap.eq_or_lt with hz|hp
  · have hc := le_antisymm ((h.single k).trans hz.ge) (h.nonneg k)
    rw [hc, zero_div, zero_mul]
    exact ((mul_eq_zero.mp hc).resolve_right hd).symm
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne', charge, mul_div_cancel_right₀ _ hd]

omit h

variable [Fintype α] [Fintype ι] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} (r : α ↪ β) (v : Visit D r)
  (π : J → List ι) (b : J → α → ℝ)

/-- Discharge the signed-price requirement of a setting before any
family of signals is defined. -/
theorem signed (h : Tariff S v.f μ route dist d M)
    (hπ : ∀ j ∈ μ.support, (π j).Perm D.order)
    (hb : ∀ j ∈ μ.support, IsLift D.A r v.f (b j) ∅ (π j))
    (hr : ∀ j ∈ μ.support, Route D.A S D.order (π j) (route j))
    {B : ℝ} (hc : M / d ≤ B) :
    SignedMean (μ.vector b - v.b) B := by
  rw [← lifted_mean r h.batch v μ π b hπ hb route hr h.balance]
  exact h.batch.signed r v.submodular fun k => (h.scalar k).trans hc

end Tariff

end
end SFM.InternalPrice
