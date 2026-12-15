module

public import SFM.EpochCountsBoard

/-!
# Support bounds at the first high radius

The first dyadic support above the rejection threshold lies within a
factor two of it and is stored in full. The size bound applies also
to each separate bundle at a low radius.
-/

@[expose] public section
namespace SFM.EpochCounts.Grid
open Budget
noncomputable section

variable {s : Scale} {n : ℕ} (D : Grid s n)

theorem middle : ∃ k : D.Radius, s.p (-960000) < D.radius k ∧
    D.radius k ≤ 2 * s.p (-960000) := by
  have hx : s.p (-960000) < D.r D.last := by
    rw [D.peak]
    exact (s.small (by decide)).trans_lt (by norm_num)
  have h : ∃ j, s.p (-960000) < D.r j := ⟨D.last,hx⟩
  have hj : Nat.find h ≤ D.last := Nat.find_min' h hx
  refine ⟨D.index (Nat.find h),?_⟩
  rw [D.at_index hj]
  refine ⟨Nat.find_spec h,?_⟩
  have hpos : 0 < Nat.find h := by
    have hf := Nat.find_spec h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hf
    exact hf.not_ge (D.upper.trans (s.mono (by decide)))
  have hp := not_lt.mp (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))
  have hd := D.double (Nat.find h - 1)
  rw [Nat.sub_add_cancel hpos] at hd
  rw [hd]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

end
end SFM.EpochCounts.Grid

namespace SFM.CenterUpdate.Host.Epoch.Row
open Finset Budget EpochCounts
open scoped Classical
noncomputable section

variable {s : Scale} {n : ℕ} {V L Ω : Type*} [Fintype V] [Fintype L] [Fintype Ω]
    {E : Epoch s n V L Ω} (R : E.Row)

theorem key :
    ∃ w : E.SlotIndex, s.p (-960000) < R.supports.r w ∧
      R.supports.r w ≤ 2 * s.p (-960000) ∧
      (R.supports.exterior w)ᶜ = R.stack.support w.1 R.t := by
  obtain ⟨k,h₁,h₂⟩ := E.D.middle
  refine ⟨(k,none),h₁,h₂,?_⟩
  change ((R.stack.piece (decks E.D E.first) R.t k none)ᶜ)ᶜ = R.stack.support k R.t
  rw [compl_compl,Stack.piece,ite_eq_left h₁]

theorem bound (w : E.SlotIndex) :
    (R.supports.r w)^2 * ((R.supports.exterior w)ᶜ.card : ℝ) ≤ s.p (-16) := by
  have h : (R.supports.exterior w)ᶜ ⊆ R.stack.support w.1 R.t := by
    change ((R.stack.piece (decks E.D E.first) R.t w.1 w.2)ᶜ)ᶜ ⊆ _
    rw [compl_compl]
    exact R.stack.inside _ _ _ _
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h))
    (sq_nonneg _)).trans ?_
  apply le_of_mul_le_mul_left _ (s.positive 16)
  rw [← mul_assoc,s.mul 16 (-16),show (16:ℤ) + -16 = 0 by decide,s.pzero]
  exact R.live w.1

end
end SFM.CenterUpdate.Host.Epoch.Row
