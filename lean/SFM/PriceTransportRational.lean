module

public import SFM.PriceTransportChoice
public import SFM.PriceTransportConstruction

/-!
# Making a finite phase law compatible with rational menus

The exact common-phase distribution might have irrational weights.
Rounding the weights *down* on a mesh of width 1/(2m), with m the
support size, retains at least half of the mass. Renormalization
therefore increases every nonnegative expectation by at most two.
No table entry is used to construct the law.
-/

@[expose] public section
namespace SFM.PriceTransport.Choice
open Finset SlabSlack MeasuredSample
open scoped Classical
noncomputable section

variable {J : Type} (μ : SlabSlack.Law J)

theorem support_pos : 0 < μ.support.card := by
  apply card_pos.mpr
  by_contra h
  have e := μ.mass
  simp [not_nonempty_iff_eq_empty.mp h] at e

def tokens (j : J) := ⌊2 * (μ.support.card : ℝ) * μ.prob j⌋₊

def total := ∑ j ∈ μ.support, (tokens μ j : ℝ)

theorem large : (μ.support.card : ℝ) ≤ total μ := by
  have h (j : J) (_hj : j ∈ μ.support) :
      2 * (μ.support.card : ℝ) * μ.prob j ≤ (tokens μ j : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have ht := sum_le_sum h
  rw [← mul_sum, μ.mass, mul_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at ht
  unfold total
  linarith only [ht]

theorem total_pos : 0 < total μ :=
  (Nat.cast_pos.mpr (support_pos μ)).trans_le (large μ)

def rounded : SlabSlack.Law J where
  support := μ.support
  prob j := (tokens μ j : ℝ) / total μ
  nonneg j _ := div_nonneg (Nat.cast_nonneg _) (total_pos μ).le
  mass := by rw [← sum_div]; exact div_self (total_pos μ).ne'

theorem rounded_probability {j : J} (hj : j ∈ μ.support) :
    (rounded μ).prob j ≤ 2 * μ.prob j := by
  have hp := μ.nonneg j hj
  refine (div_le_iff₀ (total_pos μ)).mpr ?_
  have h : (tokens μ j : ℝ) ≤ 2 * μ.support.card * μ.prob j :=
    Nat.floor_le (by positivity)
  refine h.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (large μ) (by positivity)

theorem rounded_mean {g : J → ℝ} (hg : ∀ j ∈ μ.support, 0 ≤ g j) :
    (rounded μ).mean g ≤ 2 * μ.mean g := by
  unfold Law.mean
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rounded_probability μ hj) (hg j hj)

variable {α β : Type} [Fintype α] [DecidableEq α]
    {h : History α} {D : Decoder α β} {q : ℕ}
    {v : J → Goal α β} {fallback : Goal α β}

/-- Compiles with public integral weights, only in the support.
The fallback is never used, so it need not have any special law. -/
theorem compile_rounded (hv : ∀ j ∈ μ.support, Compiles h q D (v j))
    (hz : Compiles h q D fallback) :
    Compiles h q D (fun f g => (rounded μ).mean (fun j => v j f g)) := by
  let w (j : J) (_ : Table α) := (tokens μ j : ℝ)
  have hm : ∀ j ∈ μ.support, Measured h (w j) := fun j _ => Measured.nat h _
  have hn : ∀ f, IsSubmodular f → ∀ j ∈ μ.support, 0 ≤ w j f :=
    fun _ _ _ _ => Nat.cast_nonneg _
  refine (compile hm hn hv hz).congr fun f _ g => ?_
  have ht : (∑ j ∈ μ.support, w j f) ≠ 0 := (total_pos μ).ne'
  rw [select, ite_eq_right ht, sum_div, Law.mean]
  exact sum_congr rfl fun _ _ => (div_mul_eq_mul_div _ _ _).symm

theorem compile_rounded' (hv : ∀ j ∈ μ.support, Compiles h q D (v j)) :
    Compiles h q D (fun f g => (rounded μ).mean (fun j => v j f g)) := by
  obtain ⟨j,hj⟩ := card_pos.mp (support_pos μ)
  exact compile_rounded μ hv (hv j hj)

end
end SFM.PriceTransport.Choice
