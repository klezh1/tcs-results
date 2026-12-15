module

public import SFM.EpochCountsMarked

/-!
# Sharing the filter calibration

Each epoch has either a zero loss fiber or a completed birth check.
In the second case the same calibration applies to all the marking
tickets of that epoch, including the closing visit.
-/

@[expose] public section
namespace SFM.EpochCounts.Marking.Program
open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L E α : Type} [Fintype Ω] [Fintype L] [Fintype α]
   [DecidableEq α] {H : History Ω T} {N n : ℕ}
   {U : Schedule H L E N} (P : Program U) {s : Scale} {X : L → Ω → Bool} {z : Bool → L}
   {F : Finset (Kernels.Form (Finset α))} {f : Ω → Finset α → ℝ} {b : ℝ}
   {start : E → Ω → Prop}

theorem calibration (B : FilterEpoch.Starts U.born start f X z P.erase F s n N b) :
    P.Calibrated s X z n := by
  intro e a ha
  by_cases hs : start e a
  · rcases B.run e a ha hs with h|A
    · exact Or.inl h
    · exact Or.inr (FilterBirth.at_birth H X z (U.born e) ha A.some.passed)
  · left
    intro x hx
    by_contra h
    have hv := RelativeGain.positive_view (U.born e) hx
    have hh : 0 < H.μ.p x := lt_of_le_of_ne (H.μ.nonneg x)
      (fun h' => hx.ne' (by simp [Schedule.source,kernel,← h']))
    exact hs ((B.known _ _ _ hv).mp (B.earlier e x hh h))

end
end SFM.EpochCounts.Marking.Program
