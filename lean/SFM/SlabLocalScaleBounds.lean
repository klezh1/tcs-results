module

public import SFM.SlabLocalTail

/-!
# A common factor for the live orders, their depth and the cubic debit
-/

@[expose] public section
namespace SFM.InformationCost.Large
open LiveProgress LiveProgress.Reset
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n : ℕ} {V κ : Type} [Fintype V] [Fintype κ]

theorem live_budget (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (he : Fintype.card (Design.Entries V κ n) ≤ overhead n ^ 16)
    {m : ℕ} (hp : m ≤ n) :
    4 + 2 * (Fintype.card (Design.Entries V κ n) : ℝ) ≤ (overhead n : ℝ)^256 ∧
    9 ≤ (overhead n : ℝ)^256 ∧
    (Nat.clog 2 m : ℝ) + 1 ≤ (overhead n : ℝ)^256 ∧
    128 * ((overhead n : ℝ)^256)^3 ≤ s.p 1 ∧
    Design.gap V n ≤ s.p 1 := by
  have ho : 128 ≤ (overhead n : ℝ) := by
    exact_mod_cast (show 128 ≤ 2^20 by decide).trans (overhead_min n)
  have hv := le_self_pow₀ (overhead_real n) (by decide : 256 ≠ 0)
  refine ⟨?_,(by norm_num : (9:ℝ) ≤ 128).trans (ho.trans hv),?_,?_,
    (h.gap hm).trans (h.cost 2 (by decide))⟩
  · have hc : (Fintype.card (Design.Entries V κ n) : ℝ) ≤ (overhead n : ℝ)^16 :=
      by exact_mod_cast he
    refine le_trans ?_ (pow_le_pow_right₀ (overhead_real n) (by decide : 17 ≤ 256))
    have h₁ := one_le_pow₀ (overhead_real n) (n := 16)
    have h₂ := mul_le_mul_of_nonneg_right ho (zero_le_one.trans h₁)
    rw [pow_succ' _ 16]
    linarith only [hc,h₁,h₂]
  · have ha : Nat.clog 2 m + 1 ≤ overhead n := by
      exact (Nat.add_le_add_right (Nat.clog_mono_right 2 hp) 1).trans
        (show Nat.clog 2 n + 1 ≤ overhead n by simpa using h.clog (by decide : 1 ≤ 64))
    exact (show (Nat.clog 2 m : ℝ) + 1 ≤ (overhead n : ℝ) by exact_mod_cast ha).trans hv
  · rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_right ho (by positivity)).trans ?_
    rw [← pow_succ']
    exact h.cost _ (by decide)

end
end SFM.InformationCost.Large
