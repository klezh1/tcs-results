module

public import SFM.LiveProgressReset

/-!
# A uniform upper cutoff for the primary stratum bank
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open CenterUpdate EpochCounts
noncomputable section

variable {V Ω σ κ : Type*} [Fintype V] [Fintype Ω] [Fintype κ]
  {s : Budget.Scale} (H : Current s V Ω σ κ)

theorem diameter (i j : V) : H.G.base i j ≤ 4*s.p (-15872000) := by
  have hd := H.reset.raw_nn i j
  have hu := H.reset.raw_le i j
  have ha (l : V) : 0 ≤ coeff H l := H.coeff.nn _
  have hb (l : V) : coeff H l ≤ s.p (-15872000) := H.coeff.hi _
  have he : |coeff H i - coeff H j| ≤ s.p (-15872000) := abs_sub_le_iff.mpr
    ⟨sub_le_self _ (ha j) |>.trans (hb i), sub_le_self _ (ha i) |>.trans (hb j)⟩
  have ht : discount s (H.reset.raw i j) ≤ s.p (-15872000) := by
    refine (discount_mono s hu).trans ?_
    rw [discount, Real.sqrt_one,mul_one,mul_one]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (s.mono (by decide)))
  have hw := (mul_le_of_le_one_right (ha i) hu).trans (hb i)
  change CenterUpdate.offset s (coeff H) H.reset.raw i j ≤ _
  unfold CenterUpdate.offset
  linarith only [ht, hw, weight_upper (a := coeff H i) (b := coeff H j) hd, he,
    s.nn (-15872000)]

end
end SFM.LiveProgress.Reset
