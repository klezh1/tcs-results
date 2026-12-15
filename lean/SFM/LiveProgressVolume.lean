module

public import SFM.LiveProgressRelative
public import SFM.BaseFieldPressure
public import SFM.SparsePressure

/-!
# Deciding whether to sample a family from its recorded ratios

Each grid test compares two unnormalized quantities. The test at zero
decides whether the family is absent for every retained input. In the
other case the same finite grid also pays for the error in replacing the
normalized family volume by its posterior mean.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab PressureAssembly InternalPrice.Rates
noncomputable section

variable {α ι σ β Ω W : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame.Windows
variable {A : Frame D r t Ω} (B : A.Windows W) [Fintype W]

def weighted (o : Ω) := ∑ i, B.prob i * B.mass i o

def charge (R : ℝ) := BaseField.exposed R B.prob B.mass

theorem charge_eq (R : ℝ) (o : Ω) : B.charge R o = 2 * R * B.weighted o := rfl

theorem volume_eq (h : A.Positive) (o : ↥A.ν.support) :
    (B.tables h).volume o = B.weighted o / A.θ o := by
  rw [weighted, sum_div]
  rfl

theorem normalization (h : A.Positive) (R : ℝ) (o : ↥A.ν.support) :
    B.charge R o / A.θ o = 2 * R * (B.tables h).volume o :=
  Sparse.normalize R (A.θ o) B.prob (fun i => B.mass i o)

/-- Only nonnegative ratios are needed for this use of the scalar grid. -/
structure Grid (s : Budget.Scale) : Prop where
  lower : ∀ o ∈ A.ν.support, 0 ≤ B.weighted o
  upper : ∀ o ∈ A.ν.support, B.weighted o ≤ s.n ^ 10 * A.θ o
  signs : ∃ n : ℕ, s.n = (n : ℝ) ∧
    ∀ o ∈ A.ν.support, ∀ u ∈ A.ν.support, ∀ j : ℕ, j ≤ n ^ 212 →
      (B.weighted o - (j : ℝ) * s.p (-6464000000) * A.θ o ≤ 0 ↔
       B.weighted u - (j : ℝ) * s.p (-6464000000) * A.θ u ≤ 0)

namespace Grid
variable {B} {s : Budget.Scale} (P : B.Grid s)
include P

theorem dichotomy (h : A.Positive) :
    (∀ o ∈ A.ν.support, B.weighted o = 0) ∨ (∀ o, 0 < (B.tables h).volume o) := by
  obtain ⟨n, _, hs⟩ := P.signs
  by_cases hz : ∃ o ∈ A.ν.support, B.weighted o ≤ 0
  · obtain ⟨o, ho, he⟩ := hz
    left
    intro u hu
    refine le_antisymm ?_ (P.lower u hu)
    have hh := hs o ho u hu 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hh
    exact hh.mp he
  · right
    intro o
    rw [B.volume_eq h]
    exact div_pos (lt_of_not_ge fun hu => hz ⟨o, o.property, hu⟩) (h o o.property)

theorem oscillation (h : A.Positive) (o u : ↥A.ν.support) :
    |(B.tables h).volume u - (B.tables h).volume o| ≤ s.p (-6400000000) := by
  obtain ⟨n, hn, hs⟩ := P.signs
  have he : (0 : ℝ) + ((n ^ 212 : ℕ) : ℝ) * s.p (-6464000000) = s.n ^ 10 := by
    rw [zero_add, Nat.cast_pow, ← hn, ← power, s.mul, ← power]
    rfl
  rw [B.volume_eq h, B.volume_eq h]
  refine le_trans (Resample.ratio_grid (h u u.property) (h o o.property)
    (s.nn (-6464000000)) (n ^ 212) (a := 0) ?_ ?_ ?_ ?_ ?_) (s.mono (by decide))
  · simpa only [zero_mul] using P.lower u u.property
  · simpa only [zero_mul] using P.lower o o.property
  · rw [he]; exact P.upper u u.property
  · rw [he]; exact P.upper o o.property
  · intro j hj
    simpa only [zero_add] using hs u u.property o o.property j hj

end Grid

theorem zero_nav {R : ℝ} (hz : ∀ o ∈ A.ν.support, B.weighted o = 0) :
    A.ν.nav A.θ (B.charge R) = 0 := by
  refine sum_eq_zero fun o ho => ?_
  rw [B.charge_eq R o, hz o ho, mul_zero, zero_div, mul_zero]

end Frame.Windows
end
end SFM.LiveProgress
