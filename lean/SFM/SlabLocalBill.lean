module

public import SFM.SlabLocalRecord

/-!
# Budget for the two birth measurements

This bill includes the terminal guard's time. It fits inside the
auxiliary portion of the initial installation price, so no second
birth charge is needed.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab FilterTail InformationCost
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι σ : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] {s : Budget.Scale}

structure Limits (s : Budget.Scale) (n : ℕ) (σ : Type) [Fintype σ] : Prop where
  index : s.n = n
  two : 2 ≤ n
  logs : 36 * (logTail s + 17) ≤ s.p 1
  slots : (Fintype.card σ : ℝ) ≤ 2 * s.p 31999680

namespace Limits
variable (H : Limits s n σ)
theorem of_bounds {L : Type*} [Fintype L] {C N : ℕ}
    (P : Bounds s L n C N) (h : (Fintype.card σ : ℝ) ≤ 2*s.p 31999680) :
    Limits s n σ := ⟨P.actual,P.positive,log_slack P,h⟩

include H

theorem count : (Fintype.card σ : ℝ) ≤ s.n := by
  rw [← s.unit]
  refine H.slots.trans ?_
  linarith only [s.nn 31999680,s.step_le (show (31999680 : ℤ) < 32000000 by decide)]

theorem count_nat : Fintype.card σ ≤ n := by
  have hc := H.count
  rw [H.index] at hc
  exact_mod_cast hc

theorem padding : slabSize s ≤ n := by
  apply Nat.ceil_le.mpr
  rw [← H.index,← s.unit]
  exact s.mono (by decide)

theorem samples_le : 2 * ((trials s : ℝ) + 1) ≤ s.p 1 := by
  have hx : 0 ≤ logTail s := sq_nonneg _
  have ht : (trials s : ℝ) < 6 * logTail s + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hx)
  linarith only [ht,H.logs,hx]

theorem addresses (ρ : RestrictionAudit.Labels (Fin n) α) (D : Layout α ι σ)
    (T : σ → List (Finset α)) (ht : ∀ z, (T z).length = trials s) :
    ((required ρ D T).toList.length : ℝ) ≤ 2*s.p 31999681 + 2 := by
  rw [length_toList]
  refine (Nat.cast_le.mpr (required_size ρ D T s ht)).trans ?_
  push_cast
  have hu : 2*s.p 31999681 = (2*s.p 31999680) * s.p 1 := by
    rw [mul_assoc,s.mul]; rfl
  rw [hu]
  exact add_le_add (mul_le_mul H.slots H.samples_le (by positivity)
    (mul_nonneg (by norm_num) (s.nn _))) le_rfl

theorem assembled (ρ : RestrictionAudit.Labels (Fin n) α) (D : Layout α ι σ)
    (T : σ → List (Finset α)) (ht : ∀ z, (T z).length = trials s)
    {d : ℕ} (hd : (d : ℝ) ≤ s.p 31936001) :
    ((d + (required ρ D T).toList.length : ℕ) : ℝ) ≤ s.p 31999682 := by
  rw [Nat.cast_add]
  linarith only [hd,H.addresses ρ D T ht,scale_ge s (a := 31999681) (by decide),
    s.step_le (show (31999681 : ℤ) < 31999682 by decide),
    s.mono (show (31936001 : ℤ) ≤ 31999681 by decide)]

theorem duration {d : ℕ} (hd : (d : ℝ) ≤ s.p 31999682) : d+1 ≤ n^50 := by
  have hu : (d : ℝ) < n := by
    rw [← H.index,← s.unit]
    linarith only [hd,s.positive 31999682,s.step_le (show (31999682 : ℤ) < 32000000 by decide)]
  exact (Nat.cast_lt.mp hu).trans_le (Nat.le_self_pow (by decide : 50 ≠ 0) _)

end Limits

theorem auxiliary {d P : ℕ} (hd : (d : ℝ) ≤ s.p 31999682) (hp : 1 ≤ P) :
    (d : ℝ) ≤ 16 * (P : ℝ)^4 * s.p 31999936 := by
  have hu := one_le_pow₀ (n := 4) (show 1 ≤ (P : ℝ) by exact_mod_cast hp)
  exact hd.trans ((s.mono (by decide)).trans (le_mul_of_one_le_left
    (s.nn 31999936) (by linarith)))

end
end SFM.SlabLocal
