module

public import SFM.FilterBirthRule
public import SFM.PriorOrdinaryRank

/-!
# Direct prior-row calibration at setup

This is a purely local result. For an arbitrary word memory the newest
row graph already covers every short matching, and the newest star
already includes every short fixed edge. The guard therefore supplies
both birth inequalities without any assumptions about future actions.
-/

@[expose] public section
namespace SFM.FilterBirth
open Finset Movement Resample Information Ticks Budget InformationCost Prior
open scoped Classical
noncomputable section

variable {L ι Q σ ε : Type} [Fintype ι] [Fintype L]
    (X : L → ι → Bool) (c : Bool → L) (s : Scale) (n : ℕ)
    (D : Source ι Q σ ε) (r : State ι Q σ) (hr : r.positive)

omit [Fintype L] in
theorem newest (d : ℝ) :
    close X (r.rows hr).p d = rowEligible X ((D.now r).weight (D.now r).time) d := by
  rw [D.now_weight]
  funext i j
  simp only [close,State.rows,State.mass,rowEligible,prob,div_mul_eq_mul_div,← sum_div]

theorem from_guard (h : ∀ i, 0 < r.weight i → ¬atNode X c s n D r i) :
    Valid X c s n (r.rows hr) := by
  let W := (D.now r).weight
  let t := (D.now r).time
  have covered (d) : Crossing.Covers univ (rowEligible X (W t) d)
      (rowGraph X W d (t+1)).val := by
    rw [rowGraph]
    exact (addition_spec _ _).2.2
  constructor
  · intro l a ha M hm hg
    rw [newest X D r hr] at hg
    refine le_trans (Nat.cast_le.mpr ((covered (unit l)).matching (fun i => X i a) hm hg)) ?_
    exact le_of_not_gt fun hh => h a ((r.support hr a).mp ha) ⟨l,mem_univ _,.inl hh⟩
  · intro l a ha b
    refine le_trans ?_ (show rowStar X c W (unit l) b t a ≤ bound s * unit l by
      apply le_of_not_gt
      intro hh
      cases b
      · exact h a ((r.support hr a).mp ha) ⟨l,mem_univ _,.inr (.inl hh)⟩
      · exact h a ((r.support hr a).mp ha) ⟨l,mem_univ _,.inr (.inr hh)⟩)
    rw [newest X D r hr]
    apply sum_le_sum
    intro i _
    unfold flag
    split
    · next hi =>
      have hh : ∃ k, k ≤ t ∧ rowEligible X (W k) (unit l) i (c b) := ⟨t,le_rfl,hi.1⟩
      rw [ite_eq_left (And.intro hh hi.2)]
    · split <;> simp

end
end SFM.FilterBirth

namespace SFM.Prior.Control.Task
open Budget RestrictionAudit

variable {n T : ℕ} {ι : Type} [Fintype ι] {H : Ground n → Type}
    {s : Scale} {π : Input n ι} {u : Node T ι H} {g : Ground n}

theorem stable.calibrated (h : stable s π u g) (hu : u.positive) :
    FilterBirth.Valid (bits (target π)) Sum.inl s n (u.rows hu) :=
  FilterBirth.from_guard _ _ _ _ (source T ι H) u hu
    (fun i hi hf => h.2.1 ⟨i,hi,hf⟩)

end SFM.Prior.Control.Task
