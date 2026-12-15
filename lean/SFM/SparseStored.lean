module
public import SFM.SparseEnergy
import Mathlib.Tactic.Positivity

/-!
# The stored phase event

At a fixed local input, one small common phase suffices regardless
of the support later installed. A zero budget can be handled by the
same rule, even if the law contains zero-probability entries.
-/

@[expose] public section
namespace SFM.Sparse.Stored
open Finset SlabSlack BaseField
noncomputable section

variable {X : Type*} {ν : Law X} {J : ℝ} {E : X → ℝ} {r : ℕ}

def miss (E : X → ℝ) (J : ℝ) (x : X) : ℝ := if E x ≤ 2*J then 0 else 1

def missing (E : X → ℝ) (J : ℝ) (t : Fin r → X) := ∏ i, miss E J (t i)

theorem miss_nn (E : X → ℝ) (J : ℝ) (x : X) : 0 ≤ miss E J x := by
  unfold miss
  split <;> norm_num

theorem missing_eq (E : X → ℝ) (J : ℝ) (t : Fin r → X) :
    missing E J t = 0 ↔ ∃ i, E (t i) ≤ 2*J := by
  constructor
  · intro h
    by_contra! hn
    have he (i : Fin r) : miss E J (t i) = 1 := ite_eq_right (not_le.mpr (hn i))
    simp only [missing, he,prod_const_one,one_ne_zero] at h
  · rintro ⟨i,hi⟩
    exact prod_eq_zero (mem_univ i) (ite_eq_left hi)

theorem one (hE : ∀ x ∈ ν.support, 0 ≤ E x) (h : ν.mean E ≤ J) :
    ν.mean (miss E J) ≤ 1/2 := by
  have hpos (x : X) (hx : x ∈ ν.support) : 0 ≤ ν.prob x * E x :=
    mul_nonneg (ν.nonneg x hx) (hE x hx)
  have hj : 0 ≤ J := (sum_nonneg hpos).trans h
  rcases hj.eq_or_lt with he | hp
  · subst J
    have hz : ν.mean (miss E 0) = 0 := by
      apply sum_eq_zero
      intro x hx
      by_cases hu : E x ≤ 2*0
      · rw [miss,ite_eq_left hu,mul_zero]
      have hu' : 0 < E x := by linarith only [hu]
      have hz := (single_le_sum hpos hx).trans h
      have hv := le_antisymm (nonpos_of_mul_nonpos_left hz hu') (ν.nonneg _ hx)
      rw [hv,zero_mul]
    rw [hz]
    norm_num
  · have hmean : ν.mean (fun x => 2 * J * miss E J x) ≤ ν.mean E := by
      apply ν.mono
      intro x hx
      unfold miss
      split
      · rw [mul_zero]; exact hE x hx
      · rw [mul_one]; exact le_of_not_ge (by assumption)
    rw [ν.mean_mul] at hmean
    apply le_of_mul_le_mul_left _ (show 0 < 2*J by positivity)
    linarith only [hmean,h]

theorem tail (hE : ∀ x ∈ ν.support, 0 ≤ E x) (h : ν.mean E ≤ J) (r : ℕ) :
    (trials ν r).mean (missing E J) ≤ (1/2:ℝ)^r := by
  unfold missing
  rw [trials_product]
  exact pow_le_pow_left₀ (sum_nonneg fun x hx =>
    mul_nonneg (ν.nonneg x hx) (miss_nn E J x)) (one hE h) r

end
end SFM.Sparse.Stored
