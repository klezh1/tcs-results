module

public import SFM.Movement

/-!
# A record for measuring simultaneous changes of many distances

At a label i the two signed coordinates D+dᵢⱼ±(pᵢ−pⱼ)/2 have
product tⱼ. The same weight on the neighbor j is used for both signs.
TickLoss separates the cost into relative entropy and a scalar loss
for each sign. The input of `weight` and `value` is the product row.
-/

@[expose] public section
namespace SFM.Ticks
open Finset Real Movement
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

def Z (s : ℕ) (t : ι → ℝ) := ∑ i, (t i ^ s)⁻¹

def weight (s : ℕ) (t : ι → ℝ) (i : ι) := (t i ^ s)⁻¹ / Z s t

def value (s : ℕ) (t : ι → ℝ) := log (Z s t)

def scalar (x : ℝ) := x - 1 - log x

theorem Z_pos [Nonempty ι] (s : ℕ) {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    0 < Z s t := sum_pos (fun i _ => inv_pos.mpr (pow_pos (ht i) s)) univ_nonempty

theorem weight_pos (s : ℕ) {t : ι → ℝ} (ht : ∀ i, 0 < t i) (i : ι) :
    0 < weight s t i := by
  have : Nonempty ι := ⟨i⟩
  exact div_pos (inv_pos.mpr (pow_pos (ht i) s)) (Z_pos s ht)

theorem weight_total [Nonempty ι] (s : ℕ) {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    ∑ i, weight s t i = 1 := by
  unfold weight
  rw [← sum_div]
  exact div_self (Z_pos s ht).ne'

end
end SFM.Ticks
