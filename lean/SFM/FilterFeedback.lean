module

public import SFM.FilterRegion

/-!
# Absorbing all subsequent exclusions

At birth we condition on the whole later experiment, including failures.
The rejection rate is compared with the first loss, without conditioning
the law on the event that any visit will actually be reached.
-/

@[expose] public section
namespace SFM.FilterEpoch
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω ι J K L T : Type*} [Fintype Ω] [Fintype ι] [Fintype L]
  [Fintype J] [Fintype K] {μ : Law Ω} {X : L → Ω → Bool}
  {lost : Ω → Prop} {s : Scale} {n C N : ℕ}

theorem small (F : Bounds s L n C N) :
    (2 * floor s + Fintype.card (Levels n) * (5 * (s.p 1 + 3) / cutoff s)) *
      (10 * Fintype.card (Levels n) * FilterBirth.bound s) ≤ 1 / 2 := by
  have hl : (Fintype.card (Levels n) : ℝ) ≤ s.p 1 := by
    linarith only [levels_le (C := C) F.positive, logs_slack F, s.nn 1]
  have h₁ : 1 ≤ s.p 1 := s.pzero.symm.le.trans (s.mono (by decide))
  have hd : 5 * (s.p 1 + 3) / cutoff s ≤ s.p (-32000014) := by
    rw [cutoff, div_le_iff₀ (s.positive _), s.mul]
    linarith only [h₁, s.step_le (show (1 : ℤ) < -32000014 + 32000016 by decide)]
  have hh : 0 ≤ 5 * (s.p 1 + 3) / cutoff s := by
    unfold cutoff
    have h := s.positive 32000016
    positivity
  have h₂ : 2 * floor s + Fintype.card (Levels n) * (5 * (s.p 1 + 3) / cutoff s)
      ≤ 3 * s.p (-32000013) := by
    have ht := mul_le_mul hl hd hh (s.nn 1)
    rw [s.mul, show (1:ℤ) + -32000014 = -32000013 by decide] at ht
    unfold floor
    linarith only [s.mono (show (-32000064:ℤ) ≤ -32000013 by decide), ht]
  have h₃ : 10 * Fintype.card (Levels n) * FilterBirth.bound s ≤ 10 * s.p 32000004 := by
    rw [mul_assoc, FilterBirth.bound]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hl (s.nn _)).trans_eq (s.mul _ _)) (by norm_num)
  have hn : 0 ≤ FilterBirth.bound s := s.nn _
  have ht := s.nn (-32000013)
  refine (mul_le_mul h₂ h₃ (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, s.mul, show (-32000013 : ℤ) + 32000004 = -9 by decide]
  linarith only [s.step_le (show (-9 : ℤ) < -1 by decide), s.small (show (-1 : ℤ) < 0 by decide)]

variable (A : Cover μ X ι T lost) (M : Merges A J s)
    (R : ∀ l : Levels n, Region A J K (unit l))

/-- A terminal erasure either came from the one-time slab test, a
disagreement between identified classes, or a registration overflow. -/
def Caused (initial : Ω → Prop) :=
  ∀ a, 0 < μ.p a → lost a → initial a ∨
    (∃ j ∈ univ, M.slot.hit M.erased j a) ∨ ∃ l ∈ univ, (R l).excessive s a

theorem subsequent (F : Bounds s L n C N) {z : Bool → L}
    (V : FilterBirth.Valid X z s n μ)
    (hfloor : ∀ i, 1 / (n : ℝ)^3 ≤ born μ X (A.edge i))
    {initial : Ω → Prop} (hc : Caused A M R initial) :
    prob μ.p lost ≤ 2 * prob μ.p initial := by
  obtain ⟨q,hq⟩ := A.levels F.positive hfloor
  let I := fun x => initial x ∨ ¬0 < μ.p x
  have hi : prob μ.p I = prob μ.p initial := by
    unfold prob
    apply sum_congr rfl
    intro x _
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    · simp [I, flag, not_le.mpr hx]
  rw [← hi]
  refine Epoch.epoch_bound μ A.size (A.band V q hq) M.slot M.erased
    (fun l => (R l).register F (unit_pos l)) ?_ M.count M.price ?_
    (s.nn _) (s.nn _) (s.positive _) (small F)
  · intro a _
    change A.size a ≤ 2 * ∑ l, (A.inBand q l).tally a
    rw [A.sum_band q]
    exact A.vertices_le a
  · intro a h
    by_cases ha : 0 < μ.p a
    · exact (hc a ha h).imp (.inl ·) id
    · exact .inl (.inr ha)

end
end SFM.FilterEpoch
