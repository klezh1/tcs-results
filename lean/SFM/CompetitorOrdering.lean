module

public import SFM.CompetitorShift

/-!
# Comparing endpoint scores with slab centers

If the endpoint vector is r and the comparison center is q, the scores
C q − r preserve the order across slab boundaries. An upper cut in these
scores that fails to be a prefix for the r-order must split a treated slab.
The corresponding residual is at most its width. The finite threshold sum
charges only the score span of that slab.
-/

@[expose] public section

namespace SFM.Competitor

open Finset Widths Lovasz Greedy SignBase Transport

noncomputable section

variable {ι σ : Type*} [DecidableEq ι]

/-- An upper bound on the symmetric width of the interval from P to U. -/
def WidthCap (f : Finset ι → ℝ) (P U : Finset ι) (L : ℝ) : Prop :=
  ∀ S, P ⊆ S → S ⊆ U → f S + f (P ∪ (U \ S)) - f P - f U ≤ L

/-- Both scores order the two sides of a boundary the same way.
Strictness for the first score allows an arbitrary tie order. -/
def BoundaryOrder (r w : ι → ℝ) (P : Finset ι) : Prop :=
  ∀ i ∈ P, ∀ j ∉ P, r j < r i ∧ w j ≤ w i

/-- Only inversions inside a single treated slab are allowed. -/
structure SlabOrder (P U : σ → Finset ι) (r w : ι → ℝ) (lo hi : σ → ℝ) : Prop where
  start : ∀ s, BoundaryOrder r w (P s)
  stop : ∀ s, BoundaryOrder r w (U s)
  split : ∀ i j, r j ≤ r i → w i < w j →
    ∃ s, (i ∈ U s ∧ i ∉ P s) ∧ (j ∈ U s ∧ j ∉ P s)
  span : ∀ s, lo s ≤ hi s
  inside : ∀ s i, i ∈ U s → i ∉ P s → lo s ≤ w i ∧ w i ≤ hi s

variable [Fintype ι] {f : Finset ι → ℝ} {x y r w : ι → ℝ}
  {P U : σ → Finset ι} {lo hi L : σ → ℝ}

/-- For a base tight at both endpoints, the residual at an intermediate
set is bounded by the symmetric width cap. -/
theorem residual_le_widthCap (hx : IsBase f x) {B D S : Finset ι} {M : ℝ}
    (hB : Widths.residual f x B = 0) (hD : Widths.residual f x D = 0)
    (hs : B ⊆ S) (ht : S ⊆ D) (hc : WidthCap f B D M) :
    Widths.residual f x S ≤ M := by
  have hj : S ∪ (B ∪ (D \ S)) = D := by
    rw [← union_assoc, union_eq_left.mpr hs, union_sdiff_of_subset ht]
  have hm : S ∩ (B ∪ (D \ S)) = B := by
    rw [inter_union_distrib_left, inter_eq_right.mpr hs, inter_sdiff_self, union_empty]
  have hsum := sum_union_inter (s₁ := S) (s₂ := B ∪ (D \ S)) (f := x)
  rw [hj, hm] at hsum
  unfold Widths.residual at hB hD ⊢
  linarith only [hsum, hB, hD, hx.1 (B ∪ (D \ S)), hc S hs ht]

private theorem order_tight {γ : Type*} [LinearOrder γ] (p : ι ↪ γ)
    (he : f ∅ = 0) {S : Finset ι} (hs : ∀ i ∈ S, ∀ j, p j < p i → j ∈ S) :
    Widths.residual f (greedyOn p f univ) S = 0 := by
  rw [Widths.residual, greedyOn_prefix p f hs, he, sub_zero, sub_self]

private theorem boundary_tight {γ : Type*} [LinearOrder γ] (p : ι ↪ γ)
    (he : f ∅ = 0) (hr : ∀ i j, p i < p j → r j ≤ r i)
    {B : Finset ι} (hb : BoundaryOrder r w B) :
    Widths.residual f (greedyOn p f univ) B = 0 := by
  apply order_tight p he
  intro i hi j hj
  exact by_contra fun hn => (hb i hi j hn).1.not_ge (hr j i hj)

variable [Fintype σ]

private theorem inversion_cost {γ : Type*} [LinearOrder γ] (p : ι ↪ γ)
    (hf : IsSubmodular f) (he : f ∅ = 0) (hr : ∀ i j, p i < p j → r j ≤ r i)
    (ho : SlabOrder P U r w lo hi)
    (hc : ∀ s, WidthCap f (P s) (U s) (L s)) (hn : ∀ s, 0 ≤ L s) (t : ℝ) :
    Widths.residual f (greedyOn p f univ) (upperSet w t) ≤
      ∑ s, if lo s < t ∧ t ≤ hi s then L s else 0 := by
  let S := upperSet w t
  have hnon (s : σ) (_ : s ∈ univ) :
      0 ≤ if lo s < t ∧ t ≤ hi s then L s else 0 := by
    split
    · exact hn s
    · exact le_rfl
  by_cases hs : ∀ i ∈ S, ∀ j, p j < p i → j ∈ S
  · exact (order_tight p he hs).le.trans (sum_nonneg hnon)
  simp only [not_forall] at hs
  obtain ⟨j, hj, i, hij, hi'⟩ := hs
  have hjt := (mem_upperSet _ _ _).mp hj
  have hit := lt_of_not_ge (fun h => hi' ((mem_upperSet _ _ _).mpr h))
  obtain ⟨s, ⟨hiu, hip⟩, ⟨hju, hjp⟩⟩ := ho.split i j (hr i j hij) (hit.trans_le hjt)
  have hleft : P s ⊆ S := fun k hk =>
    (mem_upperSet _ _ _).mpr (hjt.trans (ho.start s k hk j hjp).2)
  have hright : S ⊆ U s := by
    intro k hk
    exact by_contra fun h => hit.not_ge (((mem_upperSet _ _ _).mp hk).trans (ho.stop s i hiu k h).2)
  have hcost := residual_le_widthCap (isBase_greedyOn p hf he)
    (boundary_tight p he hr (ho.start s)) (boundary_tight p he hr (ho.stop s))
    hleft hright (hc s)
  have ht : lo s < t ∧ t ≤ hi s :=
    ⟨(ho.inside s i hiu hip).1.trans_lt hit, hjt.trans (ho.inside s j hju hjp).2⟩
  exact hcost.trans ((ite_eq_left ht).symm.le.trans (single_le_sum hnon (mem_univ s)))

/-- Integrate a family of finite threshold windows. Scores and endpoints
may be negative because the residual vanishes on the full set. -/
theorem windows_bound {h : Finset ι → ℝ} (he : h ∅ = 0) (hu : h univ = 0)
    (hspan : ∀ s, lo s ≤ hi s)
    (hcut : ∀ t, h (upperSet w t) ≤ ∑ s, if lo s < t ∧ t ≤ hi s then L s else 0) :
    lovasz h w ≤ ∑ s, (hi s - lo s) * L s := by
  let T := insert 0 (levels w ∪ (univ.image lo ∪ univ.image hi))
  have hne : T.Nonempty := ⟨0, mem_insert_self _ _⟩
  let m := T.min' hne
  let R := T.filter (m < ·)
  have htw (i : ι) : w i ∈ T := mem_insert_of_mem (mem_union_left _ (mem_levels w i))
  have htl (s : σ) : lo s ∈ T := mem_insert_of_mem
    (mem_union_right _ (mem_union_left _ (mem_image_of_mem lo (mem_univ s))))
  have htu (s : σ) : hi s ∈ T := mem_insert_of_mem
    (mem_union_right _ (mem_union_right _ (mem_image_of_mem hi (mem_univ s))))
  have hwin (s : σ) : ∑ t ∈ R with lo s < t ∧ t ≤ hi s, levelGap T t = hi s - lo s := by
    have hm : m ≤ lo s := min'_le T _ (htl s)
    have hr : R.filter (fun t => lo s < t ∧ t ≤ hi s) =
        T.filter (fun t => lo s < t ∧ t ≤ hi s) := by
      rw [show R = T.filter (m < ·) from rfl, filter_filter]
      exact filter_congr fun _ _ => ⟨And.right, fun h => ⟨hm.trans_lt h.1, h⟩⟩
    rw [hr, sum_levelGap (htl s) (htu s) (hspan s)]
  rw [common_levels he w T (min'_mem T hne) (fun i => min'_le T _ (htw i)) htw,
    hu, mul_zero, zero_add]
  refine (sum_le_sum (s := R) fun t _ =>
    mul_le_mul_of_nonneg_left (hcut t) (levelGap_nonneg T t)).trans_eq ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter, ← sum_mul, hwin]

/-- The complementary score sends every reversed pair into one slab. -/
theorem endpoint_loss (hf : IsSubmodular f) (he : f ∅ = 0) (hy : IsBase f y)
    (q : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ho : SlabOrder P U r (fun i => C * q i - r i) lo hi)
    (hc : ∀ s, WidthCap f (P s) (U s) (L s)) (hn : ∀ s, 0 ≤ L s) :
    Transport.loss f r y ≤ C * Transport.loss f q y + ∑ s, (hi s - lo s) * L s := by
  obtain ⟨p, hp⟩ := exists_sorted r
  let x := greedyOn p.toEmbedding f univ
  let z := fun i => C * q i - r i
  have hx : IsBase f x := isBase_greedyOn p.toEmbedding hf he
  have hwin := windows_bound (h := Widths.residual f x) (w := z) (L := L)
    (by simp [Widths.residual, he]) (residual_univ hx) ho.span
    (inversion_cost p.toEmbedding hf he hp ho hc hn)
  rw [lovasz_residual] at hwin
  have hmax : lovasz f r = ∑ i, r i * x i := greedyOn_attains p.toEmbedding he r hp
  have hzy := dot_le_lovasz hy z
  simp only [z, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at hwin hzy
  unfold Transport.loss
  simp only [sub_mul, sum_sub_distrib]
  linarith only [hmax, hwin, hzy, mul_le_mul_of_nonneg_left (dot_le_lovasz hx q) hC]

end
end SFM.Competitor
