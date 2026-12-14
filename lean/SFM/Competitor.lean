module

public import SFM.Lovasz

/-!
# Independent endpoint choices in the shifted-threshold competitor

A uniform mask on all atoms gives independent fair bits, including irrelevant
bits on the forced atoms. Reflecting complementary blocks proves the four
corner inequality on any Boolean interval. The same inequality yields a
one-draw success bound for the symmetric width pilot.
-/

@[expose] public section

namespace SFM.Competitor

open Finset Widths

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h : Finset ι → ℝ}

/-- A uniform mask selects each optional element independently. -/
def meanOn (h : Finset ι → ℝ) (I U : Finset ι) : ℝ :=
  (∑ R : Finset ι, h (I ∪ (U ∩ R))) / (Fintype.card (Finset ι) : ℝ)

/-- Ignoring bits outside the given block, pair a mask with its complement. -/
private theorem two_corners (hf : IsSubmodular h) (I B : Finset ι) :
    (Fintype.card (Finset ι) : ℝ) * (h I + h (I ∪ B)) ≤
      2 * ∑ R : Finset ι, h (I ∪ (B ∩ R)) := by
  let g (R : Finset ι) := h (I ∪ (B ∩ R))
  have hpair (R : Finset ι) : h I + h (I ∪ B) ≤ g R + g Rᶜ := by
    have hj : (I ∪ (B ∩ R)) ∪ (I ∪ (B ∩ Rᶜ)) = I ∪ B := by
      rw [union_union_union_comm, union_self, ← inter_union_distrib_left,
        union_compl, inter_univ]
    have hm : (I ∪ (B ∩ R)) ∩ (I ∪ (B ∩ Rᶜ)) = I := by
      rw [← union_inter_distrib_left, inter_inter_inter_comm, inter_compl, inter_empty, union_empty]
    have hp := hf (I ∪ (B ∩ R)) (I ∪ (B ∩ Rᶜ))
    rw [hj, hm, add_comm] at hp
    exact hp
  have hs := sum_le_sum (s := univ) fun R _ => hpair R
  have he : (∑ R : Finset ι, g Rᶜ) = ∑ R, g R :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (fun R : Finset ι => compl_compl R)) g
  rw [sum_const, nsmul_eq_mul, card_univ, sum_add_distrib, he, ← two_mul] at hs
  exact hs

/-- The four-corner inequality. The function can take either sign. -/
theorem four_corners (hf : IsSubmodular h) {I Y U : Finset ι} (hi : I ⊆ Y) (hu : Y ⊆ U) :
    h I + h Y + h (I ∪ (U \ Y)) + h U ≤ 4 * meanOn h I U := by
  let J := I ∪ (U \ Y)
  let g (R : Finset ι) := h (I ∪ (U ∩ R))
  have hpair (R : Finset ι) :
      h (I ∪ (Y ∩ R)) + h (J ∪ (Y ∩ R)) ≤ g R + g (symmDiff R Yᶜ) := by
    have hm : (I ∪ (U ∩ R)) ∩ (I ∪ (U ∩ symmDiff R Yᶜ)) = I ∪ (Y ∩ R) := by
      rw [← union_inter_distrib_left]
      ext i
      by_cases hy : i ∈ Y
      · simp [mem_symmDiff, hy, hu hy]
      · by_cases hr : i ∈ R <;> simp [mem_symmDiff, hy, hr]
    have hj : (I ∪ (U ∩ R)) ∪ (I ∪ (U ∩ symmDiff R Yᶜ)) = J ∪ (Y ∩ R) := by
      rw [union_union_union_comm, union_self]
      ext i
      by_cases hy : i ∈ Y
      · simp [J, mem_symmDiff, hy, hu hy]
      · by_cases hr : i ∈ R <;> simp [J, mem_symmDiff, hy, hr]
    rw [add_comm, ← hm, ← hj]
    exact hf _ _
  have hs := sum_le_sum (s := univ) fun R _ => hpair R
  have he : (∑ R, g (symmDiff R Yᶜ)) = ∑ R, g R :=
    Equiv.sum_comp (symmDiff_left_involutive Yᶜ).toPerm g
  rw [sum_add_distrib, sum_add_distrib, he] at hs
  have hleft := two_corners hf I Y
  have hright := two_corners hf J Y
  have hj : J ∪ Y = U := by
    rw [show J = I ∪ (U \ Y) from rfl, union_assoc, sdiff_union_self_eq_union,
      union_eq_left.mpr hu, union_eq_right.mpr (hi.trans hu)]
  rw [union_eq_right.mpr hi] at hleft
  rw [hj] at hright
  have hn : (0 : ℝ) < Fintype.card (Finset ι) := Nat.cast_pos.mpr Fintype.card_pos
  rw [meanOn, ← mul_div_assoc, le_div_iff₀ hn]
  unfold g at hs
  unfold J at hright hs
  linarith only [hleft, hright, hs]

/-- Every choice between the required and allowed sets is controlled by
four times the independent average. The optional set may overlap the required set. -/
theorem independent_endpoints (hf : IsSubmodular h) (hn : ∀ S, 0 ≤ h S)
    (I K Y : Finset ι) (hi : I ⊆ Y) (hu : Y ⊆ I ∪ K) :
    h Y ≤ 4 * meanOn h I K := by
  have he : meanOn h I (I ∪ K) = meanOn h I K := by
    unfold meanOn
    congr 1
    apply sum_congr rfl
    intro R _
    rw [union_inter_distrib_right, ← union_assoc, union_eq_left.mpr inter_subset_left]
  have hfour := four_corners hf hi hu
  rw [he] at hfour
  linarith only [hfour, hn I, hn (I ∪ ((I ∪ K) \ Y)), hn (I ∪ K)]

/-! ## Symmetric width pilot -/

omit [DecidableEq ι] in
private theorem mask_count_pos : (0 : ℝ) < Fintype.card (Finset ι) :=
  Nat.cast_pos.mpr Fintype.card_pos

/-- For a symmetric normalized submodular function, the uniform mean
is at least half any specified value. -/
theorem symmetric_mean (hf : IsSubmodular h) (he : h ∅ = 0)
    (hc : ∀ S, h Sᶜ = h S) (Y : Finset ι) :
    (Fintype.card (Finset ι) : ℝ) * h Y ≤ 2 * ∑ R, h R := by
  have hb := four_corners (h := h) hf (empty_subset Y) (subset_univ Y)
  rw [← compl_eq_univ_sdiff, empty_union, hc, he, show h univ = 0 by
    simpa using (hc ∅).trans he] at hb
  simp only [meanOn, univ_inter, empty_union] at hb
  rw [← mul_div_assoc, le_div_iff₀ (mask_count_pos (ι := ι))] at hb
  linarith only [hb]

/-- At least one third of the masks reach a quarter of the maximum.
This includes the case of vanishing width. -/
theorem symmetric_pilot_count (hf : IsSubmodular h) (he : h ∅ = 0)
    (hc : ∀ S, h Sᶜ = h S) (Y : Finset ι) (hmax : ∀ R, h R ≤ h Y) :
    Fintype.card (Finset ι) ≤ 3 * (univ.filter fun R => h Y ≤ 4 * h R).card := by
  have hu : h univ = 0 := by simpa using (hc ∅).trans he
  rcases lt_or_ge 0 (h Y) with hpos | hzero
  · have hsum : (∑ R, 4 * h R) ≤
        ∑ R, (h Y + if h Y ≤ 4 * h R then 3 * h Y else 0) := by
      apply sum_le_sum
      intro R _
      split
      · linarith only [hmax R]
      next hlt => linarith only [hlt]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const,
      card_univ, nsmul_eq_mul, nsmul_eq_mul] at hsum
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_ofNat]
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hsum, symmetric_mean hf he hc Y]
  · have hall : (univ.filter fun R => h Y ≤ 4 * h R) = univ := by
      apply filter_eq_self.mpr
      intro R _
      have hsub := hf R Rᶜ
      rw [inter_compl, union_compl, he, hu, hc] at hsub
      linarith only [hzero, hsub]
    rw [hall, card_univ]
    omega

/-- Symmetric width of a cut, without any normalization assumption on the table. -/
def cutWidth (f : Finset ι → ℝ) (R : Finset ι) := f R + f Rᶜ - f ∅ - f univ

theorem cutWidth_submodular {f : Finset ι → ℝ} (hf : IsSubmodular f) :
    IsSubmodular (cutWidth f) := by
  intro A B
  simp only [cutWidth, compl_union, compl_inter]
  linarith only [hf A B, hf Aᶜ Bᶜ]

theorem width_pilot_count {f : Finset ι → ℝ} (hf : IsSubmodular f) (Y : Finset ι)
    (hmax : ∀ R, cutWidth f R ≤ cutWidth f Y) :
    Fintype.card (Finset ι) ≤
      3 * (univ.filter fun R => cutWidth f Y ≤ 4 * cutWidth f R).card := by
  apply symmetric_pilot_count (cutWidth_submodular hf) _ _ Y hmax
  · simp [cutWidth]
  · intro S
    rw [cutWidth, cutWidth, compl_compl, add_comm (f Sᶜ)]

end
end SFM.Competitor
