module

public import SFM.Greedy

/-!
# Finite hypotheses for width comparison

The threshold representation can be refined to any common set of scores.
This gives lattice submodularity on the entire real vector space. The greedy
support formula gives the complementary convexity and translation identities.
-/

@[expose] public section

namespace SFM.Lovasz

open Finset SignBase Widths Greedy

variable {α : Type*} [Fintype α] [DecidableEq α] {f : Finset α → ℝ}

/-- Refine the threshold sum by any additional levels. The lower endpoint may
also be shifted down to a common lower bound for several score vectors. -/
theorem common_levels (he : f ∅ = 0) (y : α → ℝ) (R : Finset ℝ) {m : ℝ}
    (hm : m ∈ R) (hlo : ∀ i, m ≤ y i) (hR : ∀ i, y i ∈ R) :
    lovasz f y = m * f univ +
      ∑ t ∈ R with m < t, levelGap R t * f (upperSet y t) := by
  obtain ⟨p, hp⟩ := exists_sorted y
  let g := greedyOn p.toEmbedding f univ
  have hfull : ∑ i, g i = f univ := by rw [sum_greedyOn, he, sub_zero]
  have hrow (t : ℝ) : f (upperSet y t) = ∑ i, if i ∈ upperSet y t then g i else 0 := by
    have hprefix : ∀ i ∈ upperSet y t, ∀ j, p.toEmbedding j < p.toEmbedding i →
        j ∈ upperSet y t := by
      intro i hi j hji
      exact (mem_upperSet _ _ _).mpr (((mem_upperSet _ _ _).mp hi).trans (hp j i hji))
    rw [sum_ite_mem, univ_inter, greedyOn_prefix p.toEmbedding f hprefix, he, sub_zero]
  have hcover (i : α) :
      (∑ t ∈ R with m < t, if i ∈ upperSet y t then levelGap R t else 0) = y i - m := by
    rw [← sum_filter, filter_filter]
    simp_rw [mem_upperSet]
    exact sum_levelGap hm (hR i) (hlo i)
  have hsum : (∑ t ∈ R with m < t, levelGap R t * f (upperSet y t)) =
      ∑ i, (y i - m) * g i := by
    simp_rw [hrow, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← hcover i, sum_mul]
    apply sum_congr rfl
    intro t _
    by_cases hi : i ∈ upperSet y t <;> simp [hi]
  rw [greedyOn_attains p.toEmbedding he y hp, hsum]
  change (∑ i, y i * g i) = _
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hfull]
  ring

/-- Lattice submodularity of the extension on arbitrary real scores. -/
theorem lattice_submodular (hf : IsSubmodular f) (he : f ∅ = 0) (x y : α → ℝ) :
    lovasz f (x ⊔ y) + lovasz f (x ⊓ y) ≤ lovasz f x + lovasz f y := by
  let R := insert 0 (levels x ∪ levels y)
  have hne : R.Nonempty := ⟨0, mem_insert_self _ _⟩
  let m := R.min' hne
  have hrefine (z : α → ℝ) (hz : ∀ i, z i ∈ R) :
      lovasz f z = m * f univ + ∑ t ∈ R with m < t, levelGap R t * f (upperSet z t) :=
    common_levels he z R (min'_mem R hne) (fun i => min'_le R _ (hz i)) hz
  have hx (i : α) : x i ∈ R := mem_insert_of_mem (mem_union_left _ (mem_levels x i))
  have hy (i : α) : y i ∈ R := mem_insert_of_mem (mem_union_right _ (mem_levels y i))
  have hs (i : α) : (x ⊔ y) i ∈ R := by
    change max (x i) (y i) ∈ R
    rcases le_total (x i) (y i) with h | h
    · rw [max_eq_right h]
      exact hy i
    · rw [max_eq_left h]
      exact hx i
  have hi (i : α) : (x ⊓ y) i ∈ R := by
    change min (x i) (y i) ∈ R
    rcases le_total (x i) (y i) with h | h
    · rw [min_eq_left h]
      exact hx i
    · rw [min_eq_right h]
      exact hy i
  rw [hrefine _ hs, hrefine _ hi, hrefine _ hx, hrefine _ hy, add_add_add_comm,
    add_add_add_comm (m * f univ) _ (m * f univ)]
  apply add_le_add le_rfl
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have hsup : upperSet (x ⊔ y) t = upperSet x t ∪ upperSet y t := by
    ext i
    simp [le_max_iff]
  have hinf : upperSet (x ⊓ y) t = upperSet x t ∩ upperSet y t := by
    ext i
    simp [le_min_iff]
  rw [hsup, hinf, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hf _ _) (levelGap_nonneg _ t)

/-! ### Sublinearity and shifts -/

theorem subadditive (hf : IsSubmodular f) (he : f ∅ = 0) (x y : α → ℝ) :
    lovasz f (x + y) ≤ lovasz f x + lovasz f y := by
  obtain ⟨g, hg, hxy⟩ := (lovasz_isGreatest_base hf he (x + y)).1
  rw [hxy]
  simp_rw [Pi.add_apply, add_mul, sum_add_distrib]
  exact add_le_add (dot_le_lovasz hg x) (dot_le_lovasz hg y)

theorem nonneg_smul (he : f ∅ = 0) (x : α → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    lovasz f (a • x) = a * lovasz f x := by
  obtain ⟨p, hp⟩ := exists_sorted x
  have hpa : ∀ i j, p.toEmbedding i < p.toEmbedding j → (a • x) j ≤ (a • x) i :=
    fun i j hij => mul_le_mul_of_nonneg_left (hp i j hij) ha
  rw [greedyOn_attains p.toEmbedding he _ hpa, greedyOn_attains p.toEmbedding he x hp, mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem sublinear (hf : IsSubmodular f) (he : f ∅ = 0) (x y : α → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lovasz f (a • x + b • y) ≤ a * lovasz f x + b * lovasz f y := by
  rw [← nonneg_smul he x ha, ← nonneg_smul he y hb]
  exact subadditive hf he _ _

/-- A common translation adds a linear term determined by the whole ground set. -/
theorem translate (he : f ∅ = 0) (x : α → ℝ) (c : ℝ) :
    lovasz f (fun i => x i + c) = lovasz f x + c * f univ := by
  obtain ⟨p, hp⟩ := exists_sorted x
  have hpc : ∀ i j, p.toEmbedding i < p.toEmbedding j → x j + c ≤ x i + c :=
    fun i j hij => add_le_add_left (hp i j hij) c
  rw [greedyOn_attains p.toEmbedding he (fun i => x i + c) hpc,
    greedyOn_attains p.toEmbedding he x hp]
  simp_rw [add_mul, sum_add_distrib, ← mul_sum, sum_greedyOn, he, sub_zero]

/-! ### The centered width as a function of the perturbation -/

omit [DecidableEq α] in
theorem width_zero (f : Finset α → ℝ) (q : α → ℝ) : centeredWidth f q 0 = 0 := by
  rw [centeredWidth, add_zero, sub_zero, two_mul, sub_self]

omit [DecidableEq α] in
theorem width_even (f : Finset α → ℝ) (q x : α → ℝ) :
    centeredWidth f q (-x) = centeredWidth f q x := by
  rw [centeredWidth, centeredWidth, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

/-- A one-sided loss is bounded by the centered width if the base attains the center. -/
theorem residual_le_width {g : α → ℝ} (hg : IsBase f g) {q : α → ℝ}
    (hq : lovasz f q = ∑ i, q i * g i) (x : α → ℝ) :
    lovasz f (q + x) - (∑ i, (q + x) i * g i) ≤ centeredWidth f q x := by
  rw [← lovasz_residual, width_eq_residual hq]
  exact le_add_of_nonneg_right (lovasz_nonneg (residual_nonneg hg) (residual_univ hg) _)

theorem width_nonneg (hf : IsSubmodular f) (he : f ∅ = 0) (q x : α → ℝ) :
    0 ≤ centeredWidth f q x := by
  obtain ⟨g, hg, hq⟩ := (lovasz_isGreatest_base hf he q).1
  exact (sub_nonneg.mpr (dot_le_lovasz hg _)).trans (residual_le_width hg hq x)

theorem width_translate (he : f ∅ = 0) (q x : α → ℝ) (c : ℝ) :
    centeredWidth f q (fun i => x i + c) = centeredWidth f q x := by
  have hp : q + (fun i => x i + c) = fun i => (q + x) i + c :=
    funext fun i => (add_assoc (q i) (x i) c).symm
  have hm : q - (fun i => x i + c) = fun i => (q - x) i + -c :=
    funext fun i => (sub_add_eq_sub_sub (q i) (x i) c).trans (sub_eq_add_neg _ _)
  rw [centeredWidth, centeredWidth, hp, hm, translate he (q + x) c, translate he (q - x) (-c)]
  ring

theorem width_lattice_submodular (hf : IsSubmodular f) (he : f ∅ = 0) (q x y : α → ℝ) :
    centeredWidth f q (x ⊔ y) + centeredWidth f q (x ⊓ y) ≤
      centeredWidth f q x + centeredWidth f q y := by
  unfold centeredWidth
  have hp : q + (x ⊔ y) = (q + x) ⊔ (q + y) := funext fun i => add_sup (x i) (y i) (q i)
  have hi : q + (x ⊓ y) = (q + x) ⊓ (q + y) := funext fun i => add_inf (x i) (y i) (q i)
  have hm : q - (x ⊔ y) = (q - x) ⊓ (q - y) := funext fun i => sub_sup (x i) (y i) (q i)
  have hj : q - (x ⊓ y) = (q - x) ⊔ (q - y) := funext fun i => sub_inf (x i) (y i) (q i)
  rw [hp, hi, hm, hj]
  linarith only [lattice_submodular hf he (q + x) (q + y),
    lattice_submodular hf he (q - x) (q - y)]

theorem width_convex (hf : IsSubmodular f) (he : f ∅ = 0) (q x y : α → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    centeredWidth f q (a • x + b • y) ≤
      a * centeredWidth f q x + b * centeredWidth f q y := by
  have hp : q + (a • x + b • y) = a • (q + x) + b • (q + y) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [congrArg (fun t => t * q i) hab]
  have hm : q - (a • x + b • y) = a • (q - x) + b • (q - y) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [congrArg (fun t => t * q i) hab]
  unfold centeredWidth
  rw [hp, hm]
  linarith only [sublinear hf he (q + x) (q + y) ha hb,
    sublinear hf he (q - x) (q - y) ha hb, congrArg (fun t => t * lovasz f q) hab]

/-! ### Finite Hessian comparison -/

section Matrix

omit [DecidableEq α]

/-- A directional quadratic form, written without choosing a basis order. -/
noncomputable def quadratic (H : α → α → ℝ) (v : α → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * v i * v j

/-- Each unordered pair occurs twice in this sum. -/
theorem twice_quadratic (H : α → α → ℝ) (hs : ∀ i j, H i j = H j i)
    (hr : ∀ i, ∑ j, H i j = 0) (v : α → ℝ) :
    2 * quadratic H v = ∑ i, ∑ j, -H i j * (v i - v j) ^ 2 := by
  have hrow : ∑ i, ∑ j, H i j * (v i) ^ 2 = 0 := by
    apply sum_eq_zero
    intro i _
    rw [← sum_mul, hr, zero_mul]
  have hcol : ∑ i, ∑ j, H i j * (v j) ^ 2 = 0 := by
    rw [sum_comm]
    calc
      _ = ∑ j, ∑ i, H j i * (v j) ^ 2 :=
        sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs i j]
      _ = 0 := hrow
  symm
  calc
    _ = ∑ i, ∑ j, (2 * (H i j * v i * v j) - H i j * (v i) ^ 2 - H i j * (v j) ^ 2) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp_rw [sum_sub_distrib, hrow, hcol, sub_zero, ← mul_sum]
      rfl

variable {ι : Type*}

/-- For a symmetric matrix with nonpositive off-diagonal entries and zero
row sums, pairwise squared-distance domination compares the quadratic forms. -/
theorem hessian_comparison (H : α → α → ℝ) (hs : ∀ i j, H i j = H j i)
    (hr : ∀ i, ∑ j, H i j = 0) (ho : ∀ i j, i ≠ j → H i j ≤ 0)
    (A : Finset ι) (w : ι → α → ℝ) (v : α → ℝ)
    (hd : ∀ i j, (v i - v j) ^ 2 ≤ ∑ a ∈ A, (w a i - w a j) ^ 2) :
    quadratic H v ≤ ∑ a ∈ A, quadratic H (w a) := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 from two_pos)
  rw [mul_sum]
  simp_rw [twice_quadratic H hs hr]
  rw [sum_comm (s := A)]
  apply sum_le_sum
  intro i _
  rw [sum_comm (s := A)]
  apply sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hd i j) (neg_nonneg.mpr (ho i j hij))

omit [Fintype α] in
/-- Scale the coordinates and target by two nonnegative constants. The bound
needed by the Hessian comparison only uses a single maximizer per pair. -/
theorem scaled_distances (A : Finset ι) (hA : A.Nonempty) (v : ι → α → ℝ) (u : α → ℝ)
    {r s c : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hsc : s * c ≤ r)
    (hd : ∀ i j, |u i - u j| ≤ c * A.sup' hA (fun a => |v a i - v a j|)) (i j : α) :
    ((s • u) i - (s • u) j) ^ 2 ≤ ∑ a ∈ A, ((r • v a) i - (r • v a) j) ^ 2 := by
  obtain ⟨a, ha, heq⟩ := exists_mem_eq_sup' hA (fun a => |v a i - v a j|)
  calc
    _ ≤ ((r • v a) i - (r • v a) j) ^ 2 := by
      apply sq_le_sq.mpr
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
      have h := mul_le_mul_of_nonneg_left (hd i j) hs
      rw [heq, ← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right hsc (abs_nonneg _))
    _ ≤ _ := single_le_sum (fun b _ => sq_nonneg ((r • v b) i - (r • v b) j)) ha

end Matrix

end SFM.Lovasz
