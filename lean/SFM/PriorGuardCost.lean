module

public import SFM.PriorDimension

/-!
# Separating permanent mistakes from batch failures
-/

@[expose] public section
namespace SFM.Prior
open Finset Kernels Movement
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T t : ℕ}
    (P : Problem Ω Code Q A R Y S) (π : Law Ω ι) (F : Rule ι Q R Y B σ S) (z : σ)

namespace Rule
open Budget
variable [Fintype R] (select : State ι Q σ → Prop)

/-- A failed check is either charged to one public attempt on a row,
or covered by the union of other exceptional events. The latter need
not be decided at the stopping time. -/
theorem split_checks (other : Point ι R B T → Prop)
    (cover : ∀ w, 0 < (F.distribution P π z T).p w → ¬ other w →
      (∀ t < T, ¬ F.lossesAt P π z select t w) → ¬ F.rejected P π z w) :
    prob (F.distribution P π z T).p (F.rejected P π z) ≤
      prob (F.distribution P π z T).p other +
        ∑ t ∈ range T, prob (F.distribution P π z T).p (F.lossesAt P π z select t) := by
  let μ := F.distribution P π z T
  unfold prob
  rw [sum_comm (s := range T), ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  simp only [← mul_sum, ← mul_add]
  rcases (μ.nonneg w).eq_or_lt with hw | hw
  · change μ.p w * _ ≤ μ.p w * _
    rw [← hw, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ hw.le
  have hp (E : Point ι R B T → Prop) : 0 ≤ flag E w := by
    unfold flag
    split <;> norm_num
  have hn (t : ℕ) (_ : t ∈ range T) := hp (F.lossesAt P π z select t)
  by_cases hf : F.rejected P π z w
  · rw [show flag (F.rejected P π z) w = 1 by simp [flag, hf]]
    by_cases ho : other w
    · exact le_add_of_le_of_nonneg (by simp [flag, ho]) (sum_nonneg hn)
    have hx : ∃ t < T, F.lossesAt P π z select t w := by
      by_contra! he
      exact cover w hw ho he hf
    obtain ⟨t,ht,ha⟩ := hx
    apply le_add_of_nonneg_of_le (hp _)
    exact (show (1 : ℝ) ≤ flag (F.lossesAt P π z select t) w by simp [flag, ha]).trans
      (single_le_sum hn (mem_range.mpr ht))
  · rw [show flag (F.rejected P π z) w = 0 by simp [flag, hf]]
    exact add_nonneg (hp _) (sum_nonneg hn)

theorem guard_cost (s : Scale)
    (count : (∑ t ∈ range T, prob (F.distribution P π z T).p (fun w =>
      F.attempt P π z select ((List.ofFn w.2).take t))) ≤ s.n)
    (risk : ∀ l : List (Letter R B), l.length < T → F.attempt P π z select l →
      ∀ hu : (F.read P π z l).positive,
        prob ((F.read P π z l).rows hu).p ((F.step (F.read P π z l)).action.fault) ≤
          s.p (-32000032))
    (other : Point ι R B T → Prop)
    (rare : prob (F.distribution P π z T).p other ≤ 1 / 20)
    (cover : ∀ w, 0 < (F.distribution P π z T).p w → ¬ other w →
      (∀ t < T, ¬ F.lossesAt P π z select t w) → ¬ F.rejected P π z w) :
    prob (F.distribution P π z T).p (F.rejected P π z) ≤ 1 / 20 + s.p (-32) := by
  refine le_trans (F.split_checks P π z select other cover) (add_le_add rare ?_)
  apply le_trans (sum_le_sum (fun t ht => F.step_bound P π z select (mem_range.mp ht) risk))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left count (s.nn _))
  rw [← s.unit, s.mul]
  exact le_rfl

end Rule
end
end SFM.Prior
