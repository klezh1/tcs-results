module

public import SFM.Core

/-!
Finite threshold sums and the oriented comparison in the width argument.
The minimum value of a cut separating an ordered pair gives a lower bound
on every separating layer. Conversely, unions of intersections of such
cuts reconstruct an arbitrary layer. Summing both inequalities with the
exact gaps between distinct scores gives the comparison.
-/

@[expose] public section

namespace SFM.Widths

open Finset

noncomputable section

variable {α : Type*} [Fintype α]

/-! ### Exact layer lengths -/

/-- Distance to the next smaller score, zero at the lowest score. -/
def levelGap (R : Finset ℝ) (t : ℝ) : ℝ :=
  if h : (R.filter (· < t)).Nonempty then t - (R.filter (· < t)).max' h else 0

theorem levelGap_nonneg (R : Finset ℝ) (t : ℝ) : 0 ≤ levelGap R t := by
  unfold levelGap
  split
  · next h => exact sub_nonneg.mpr (mem_filter.mp (max'_mem _ h)).2.le
  · exact le_rfl

/-- Telescoping over the distinct values in a half-open interval. -/
theorem sum_levelGap {R : Finset ℝ} {a b : ℝ} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≤ b) :
    ∑ t ∈ R with a < t ∧ t ≤ b, levelGap R t = b - a := by
  generalize hT : R.filter (fun t => a < t ∧ t ≤ b) = T
  induction T using Finset.strongInductionOn generalizing b with
  | _ T ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · subst T
      rw [sub_self]
      exact sum_eq_zero fun _ ht => False.elim <|
        (mem_filter.mp ht).2.1.not_ge (mem_filter.mp ht).2.2
    have hbT : b ∈ T := hT ▸ mem_filter.mpr ⟨hb, hlt, le_rfl⟩
    have hu : (R.filter (· < b)).Nonempty := ⟨a, mem_filter.mpr ⟨ha, hlt⟩⟩
    let c := (R.filter (· < b)).max' hu
    obtain ⟨hc, hcb⟩ := mem_filter.mp (max'_mem _ hu)
    have hac : a ≤ c := le_max' _ a (mem_filter.mpr ⟨ha, hlt⟩)
    have hcut : R.filter (fun t => a < t ∧ t ≤ c) = T.erase b := by
      rw [← hT]
      ext t
      simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨ht, hat, htc⟩
        exact ⟨(htc.trans_lt hcb).ne, ht, hat, htc.trans hcb.le⟩
      · rintro ⟨hne, ht, hat, htb⟩
        exact ⟨ht, hat, le_max' _ t (mem_filter.mpr ⟨ht, htb.lt_of_ne hne⟩)⟩
    have hgap : levelGap R b = b - c := dite_eq_left hu
    rw [← sum_erase_add T _ hbT, ih _ (erase_ssubset hbT) hc hac hcut, hgap]
    ring

/-- All the distinct scores. -/
def levels (y : α → ℝ) : Finset ℝ := univ.image y

theorem mem_levels (y : α → ℝ) (i : α) : y i ∈ levels y :=
  mem_image_of_mem y (mem_univ i)

/-- The upper threshold set, including ties. -/
def upperSet (y : α → ℝ) (t : ℝ) : Finset α := univ.filter (fun i => t ≤ y i)

@[simp] theorem mem_upperSet (y : α → ℝ) (t : ℝ) (i : α) :
    i ∈ upperSet y t ↔ t ≤ y i := by
  simp [upperSet]

/-- The minimum score on nonempty grounds. The empty ground uses zero. -/
def lowerScore (y : α → ℝ) : ℝ :=
  if h : (levels y).Nonempty then (levels y).min' h else 0

/-- Lovász extension of a normalized table, by its finite threshold formula. -/
def lovasz (f : Finset α → ℝ) (y : α → ℝ) : ℝ :=
  lowerScore y * f univ +
    ∑ t ∈ levels y, levelGap (levels y) t * f (upperSet y t)

/-- Symmetric width at a prescribed center. -/
def centeredWidth (f : Finset α → ℝ) (q v : α → ℝ) : ℝ :=
  lovasz f (q + v) + lovasz f (q - v) - 2 * lovasz f q

theorem lovasz_nonneg {h : Finset α → ℝ} (hn : ∀ S, 0 ≤ h S) (hu : h univ = 0)
    (y : α → ℝ) : 0 ≤ lovasz h y := by
  rw [lovasz, hu, mul_zero, zero_add]
  exact sum_nonneg fun t _ => mul_nonneg (levelGap_nonneg _ t) (hn _)

variable [DecidableEq α]

/-- The integral of a coordinate's threshold indicator above the lowest score. -/
theorem sum_covered_gaps (y : α → ℝ) (i : α) :
    (∑ t ∈ levels y, if i ∈ upperSet y t then levelGap (levels y) t else 0) =
      y i - lowerScore y := by
  have hi := mem_levels y i
  have h : (levels y).Nonempty := ⟨_, hi⟩
  let m := (levels y).min' h
  have hm : ∀ t ∈ levels y, m ≤ t := min'_le (levels y)
  have hlow : lowerScore y = m := dite_eq_left h
  rw [hlow, ← sum_levelGap (min'_mem _ h) hi (hm _ hi), ← sum_filter]
  symm
  apply sum_subset
  · intro t ht
    obtain ⟨hmem, _, hupper⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hmem, (mem_upperSet _ _ _).mpr hupper⟩
  · intro t ht hnot
    obtain ⟨hmem, hupper⟩ := mem_filter.mp ht
    have htm : t ≤ m := le_of_not_gt fun hlt =>
      hnot <| mem_filter.mpr ⟨hmem, hlt, (mem_upperSet _ _ _).mp hupper⟩
    unfold levelGap
    apply dite_eq_right
    rintro ⟨r, hr⟩
    obtain ⟨hr', hrt⟩ := mem_filter.mp hr
    exact hrt.not_ge (htm.trans (hm _ hr'))

/-- The total length of thresholds containing `i` and missing `j`. -/
theorem sum_separating_gaps (y : α → ℝ) (i j : α) :
    (∑ t ∈ levels y, if i ∈ upperSet y t ∧ j ∉ upperSet y t
      then levelGap (levels y) t else 0) = max (y i - y j) 0 := by
  rw [← sum_filter]
  have hf : (levels y).filter (fun t => i ∈ upperSet y t ∧ j ∉ upperSet y t) =
      (levels y).filter (fun t => y j < t ∧ t ≤ y i) := by
    ext t
    simp only [mem_filter, mem_upperSet, not_le, and_comm]
  rw [hf]
  rcases le_total (y j) (y i) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact sum_levelGap (mem_levels y j) (mem_levels y i) h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact sum_eq_zero fun _ ht => False.elim <|
      (mem_filter.mp ht).2.1.not_ge ((mem_filter.mp ht).2.2.trans h)

/-! ### Removing a base -/

/-- Subtract the modular function induced by `g`. -/
def residual (f : Finset α → ℝ) (g : α → ℝ) (S : Finset α) : ℝ :=
  f S - ∑ i ∈ S, g i

variable {f h : Finset α → ℝ} {g : α → ℝ}

omit [Fintype α] in
theorem submodular_residual (hf : IsSubmodular f) (g : α → ℝ) :
    IsSubmodular (residual f g) := by
  intro A B
  unfold residual
  linarith only [hf A B, sum_union_inter (s₁ := A) (s₂ := B) (f := g)]

omit [DecidableEq α] in
theorem residual_nonneg (hg : IsBase f g) (S : Finset α) : 0 ≤ residual f g S :=
  sub_nonneg.mpr (hg.1 S)

omit [DecidableEq α] in
theorem residual_univ (hg : IsBase f g) : residual f g univ = 0 :=
  sub_eq_zero.mpr hg.2.symm

/-- The finite threshold formula subtracts the linear form exactly, at any scores. -/
theorem lovasz_residual (f : Finset α → ℝ) (g y : α → ℝ) :
    lovasz (residual f g) y = lovasz f y - ∑ i, y i * g i := by
  have heq (S : Finset α) : ∑ i ∈ S, g i = ∑ i, if i ∈ S then g i else 0 := by
    rw [sum_ite_mem, univ_inter]
  have hlayers : (∑ t ∈ levels y, levelGap (levels y) t * ∑ i ∈ upperSet y t, g i) =
      ∑ i, (y i - lowerScore y) * g i := by
    simp_rw [heq, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_covered_gaps y i, sum_mul]
    apply sum_congr rfl
    intro t _
    by_cases hi : i ∈ upperSet y t <;> simp [hi]
  unfold lovasz residual
  simp_rw [mul_sub, sum_sub_distrib]
  rw [hlayers]
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

/-- Every base gives a lower bound at any scores, including negative ones. -/
theorem dot_le_lovasz (hg : IsBase f g) (y : α → ℝ) :
    ∑ i, y i * g i ≤ lovasz f y := by
  rw [← sub_nonneg, ← lovasz_residual]
  exact lovasz_nonneg (residual_nonneg hg) (residual_univ hg) y

/-- For a base attaining the support at the center, the two shifted residual
values sum to the centered width. -/
theorem width_eq_residual {q : α → ℝ} (hq : lovasz f q = ∑ i, q i * g i) (v : α → ℝ) :
    centeredWidth f q v = lovasz (residual f g) (q + v) + lovasz (residual f g) (q - v) := by
  rw [centeredWidth, hq, lovasz_residual, lovasz_residual]
  simp_rw [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  ring

/-! ### Witness cuts -/

omit [Fintype α] in
private theorem biUnion_bound (hs : IsSubmodular h) (hn : ∀ S, 0 ≤ h S) (he : h ∅ = 0)
    (A : Finset α) (T : α → Finset α) :
    h (A.biUnion T) ≤ ∑ i ∈ A, h (T i) := by
  induction A using Finset.induction_on with
  | empty => simp [he]
  | @insert i A hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (le_add_of_nonneg_right (hn _)).trans <|
      (hs (T i) (A.biUnion T)).trans (add_le_add le_rfl ih)

private theorem inf_bound (hs : IsSubmodular h) (hn : ∀ S, 0 ≤ h S) (hu : h univ = 0)
    (A : Finset α) (T : α → Finset α) :
    h (A.inf T) ≤ ∑ j ∈ A, h (T j) := by
  induction A using Finset.induction_on with
  | empty => simp [top_eq_univ, hu]
  | @insert j A hj ih =>
    rw [inf_insert, sum_insert hj]
    exact (le_add_of_nonneg_left (hn _)).trans <|
      (hs (T j) (A.inf T)).trans (add_le_add le_rfl ih)

/-- Any family of witnesses for the pairs crossing a cut gives an upper bound.
The empty union and empty intersection handle the two trivial cuts. -/
theorem witness_cut_bound (hs : IsSubmodular h) (hn : ∀ S, 0 ≤ h S) (he : h ∅ = 0)
    (hu : h univ = 0) (S : Finset α) (T : α → α → Finset α)
    (hT : ∀ i ∈ S, ∀ j ∈ Sᶜ, i ∈ T i j ∧ j ∉ T i j) :
    h S ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, h (T i j) := by
  have hcover : S.biUnion (fun i => Sᶜ.inf (T i)) = S := by
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      by_contra hxS
      have hxc := mem_compl.mpr hxS
      have hsub : Sᶜ.inf (T i) ⊆ T i x := Finset.inf_le hxc
      exact (hT i hi x hxc).2 (hsub hx)
    · intro hx
      refine ⟨x, hx, singleton_subset_iff.mp ?_⟩
      exact Finset.le_inf fun j hj => singleton_subset_iff.mpr (hT x hx j hj).1
  calc
    h S = h (S.biUnion (fun i => Sᶜ.inf (T i))) := congrArg h hcover.symm
    _ ≤ ∑ i ∈ S, h (Sᶜ.inf (T i)) := biUnion_bound hs hn he S _
    _ ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, h (T i j) :=
      sum_le_sum fun i _ => inf_bound hs hn hu _ (T i)

theorem exists_pairCut (h : Finset α → ℝ) {i j : α} (hij : i ≠ j) :
    ∃ T : Finset α, (i ∈ T ∧ j ∉ T) ∧ (∀ S, i ∈ S → j ∉ S → h T ≤ h S) := by
  let A := univ.powerset.filter (fun S : Finset α => i ∈ S ∧ j ∉ S)
  have hA (S : Finset α) : S ∈ A ↔ i ∈ S ∧ j ∉ S := by simp [A]
  have hne : A.Nonempty := ⟨{i}, (hA _).mpr (by simp [hij.symm])⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image A h hne
  exact ⟨T, (hA _).mp hT, fun S hi hj => hmin S ((hA _).mpr ⟨hi, hj⟩)⟩

/-- A minimum cut containing `i` and missing `j`. The diagonal is set to the empty cut. -/
def pairCut (h : Finset α → ℝ) (i j : α) : Finset α :=
  if hij : i = j then ∅ else (exists_pairCut h hij).choose

theorem pairCut_spec (h : Finset α → ℝ) {i j : α} (hij : i ≠ j) :
    (i ∈ pairCut h i j ∧ j ∉ pairCut h i j) ∧
      (∀ S, i ∈ S → j ∉ S → h (pairCut h i j) ≤ h S) := by
  rw [pairCut, dite_eq_right hij]
  exact (exists_pairCut h hij).choose_spec

private theorem cut_le_pair_sum (hs : IsSubmodular h) (hn : ∀ S, 0 ≤ h S)
    (he : h ∅ = 0) (hu : h univ = 0) (S : Finset α) :
    h S ≤ ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then h (pairCut h i j) else 0 := by
  have hrow (i : α) : (∑ j, if i ∈ S ∧ j ∉ S then h (pairCut h i j) else 0) =
      if i ∈ S then ∑ j ∈ Sᶜ, h (pairCut h i j) else 0 := by
    by_cases hi : i ∈ S
    · simp only [hi, true_and, ↓reduceIte]
      rw [← sum_filter, filter_notMem_eq_sdiff, compl_eq_univ_sdiff]
    · simp [hi]
  simp_rw [hrow]
  rw [sum_ite_mem, univ_inter]
  apply witness_cut_bound hs hn he hu S (pairCut h)
  intro i hi j hj
  have hij : i ≠ j := fun e => (mem_compl.mp hj) (e ▸ hi)
  exact (pairCut_spec h hij).1

/-! ### Weighted layers and directed differences -/

variable {ι : Type*}

/-- Each separating layer costs at least the minimum directed cut.
The layers need not be nested. -/
theorem pair_le_layers (hn : ∀ S, 0 ≤ h S) (R : Finset ι) (w : ι → ℝ)
    (T : ι → Finset α) (hw : ∀ t ∈ R, 0 ≤ w t) (i j : α) :
    (∑ t ∈ R, if i ∈ T t ∧ j ∉ T t then w t else 0) * h (pairCut h i j) ≤
      ∑ t ∈ R, w t * h (T t) := by
  rw [sum_mul]
  apply sum_le_sum
  intro t ht
  by_cases hsep : i ∈ T t ∧ j ∉ T t
  · have hij : i ≠ j := fun e => hsep.2 (e ▸ hsep.1)
    rw [ite_eq_left hsep]
    exact mul_le_mul_of_nonneg_left ((pairCut_spec h hij).2 _ hsep.1 hsep.2) (hw t ht)
  · rw [ite_eq_right hsep, zero_mul]
    exact mul_nonneg (hw t ht) (hn _)

/-- The total cost of layers is bounded by the sum of pair contributions. -/
theorem layers_le_pair_sum (hs : IsSubmodular h) (hn : ∀ S, 0 ≤ h S) (he : h ∅ = 0)
    (hu : h univ = 0) (R : Finset ι) (w : ι → ℝ) (T : ι → Finset α)
    (hw : ∀ t ∈ R, 0 ≤ w t) :
    ∑ t ∈ R, w t * h (T t) ≤
      ∑ i, ∑ j, (∑ t ∈ R, if i ∈ T t ∧ j ∉ T t then w t else 0) * h (pairCut h i j) := by
  calc
    _ ≤ ∑ t ∈ R, w t * ∑ i, ∑ j, if i ∈ T t ∧ j ∉ T t then h (pairCut h i j) else 0 :=
      sum_le_sum fun t ht =>
        mul_le_mul_of_nonneg_left (cut_le_pair_sum hs hn he hu (T t)) (hw t ht)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      apply sum_congr rfl
      intro t _
      by_cases hsep : i ∈ T t ∧ j ∉ T t <;> simp [hsep]

/-- Each directed difference, times its minimum cut, is bounded by the extension. -/
theorem pair_le_lovasz (hn : ∀ S, 0 ≤ h S) (hu : h univ = 0) (y : α → ℝ) (i j : α) :
    max (y i - y j) 0 * h (pairCut h i j) ≤ lovasz h y := by
  rw [← sum_separating_gaps, lovasz, hu, mul_zero, zero_add]
  exact pair_le_layers hn _ _ _ (fun t _ => levelGap_nonneg _ t) i j

/-- Integrate the cut bound with no rounding loss. -/
theorem lovasz_le_pair_sum (hs : IsSubmodular h) (hn : ∀ S, 0 ≤ h S) (he : h ∅ = 0)
    (hu : h univ = 0) (y : α → ℝ) :
    lovasz h y ≤ ∑ i, ∑ j, max (y i - y j) 0 * h (pairCut h i j) := by
  rw [lovasz, hu, mul_zero, zero_add]
  simp_rw [← sum_separating_gaps y]
  exact layers_le_pair_sum hs hn he hu _ _ _ (fun t _ => levelGap_nonneg _ t)

/-! ### Oriented comparison -/

/-- It suffices to dominate each positive directed difference by a score
vector whose extension costs at most `B`. Different pairs may use different probes. -/
theorem oriented_of_probes (hs : IsSubmodular h) (hn : ∀ S, 0 ≤ h S) (he : h ∅ = 0)
    (hu : h univ = 0) {n : ℕ} (hcard : Fintype.card α ≤ n) (y : α → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hprobe : ∀ i j, y j < y i → ∃ z : α → ℝ, y i - y j ≤ z i - z j ∧ lovasz h z ≤ B) :
    lovasz h y ≤ (n : ℝ) ^ 2 * B := by
  have hpair (i j : α) : max (y i - y j) 0 * h (pairCut h i j) ≤ B := by
    rcases lt_or_ge (y j) (y i) with hlt | hge
    · obtain ⟨z, hz, hcost⟩ := hprobe i j hlt
      exact (mul_le_mul_of_nonneg_right (max_le_max hz le_rfl) (hn _)).trans <|
        (pair_le_lovasz hn hu z i j).trans hcost
    · rw [max_eq_right (sub_nonpos.mpr hge), zero_mul]
      exact hB
  calc
    _ ≤ ∑ i, ∑ j, max (y i - y j) 0 * h (pairCut h i j) := lovasz_le_pair_sum hs hn he hu y
    _ ≤ ∑ _i : α, ∑ _j : α, B := sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ = (Fintype.card α : ℝ) ^ 2 * B := by simp [nsmul_eq_mul, sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) 2) hB

/-- The residual form of the oriented comparison. The center need not be tight
if the budget is the sum of both shifted residuals at each coordinate. -/
theorem oriented_residual (hs : IsSubmodular h) (hn : ∀ S, 0 ≤ h S) (he : h ∅ = 0)
    (hu : h univ = 0) {n : ℕ} (hcard : Fintype.card α ≤ n) (q y : α → ℝ)
    (A : Finset ι) (hA : A.Nonempty) (v : ι → α → ℝ)
    (hdom : ∀ i j, |(y i - y j) - (q i - q j)| ≤ A.sup' hA (fun a => |v a i - v a j|)) :
    lovasz h y ≤ (n : ℝ) ^ 2 * ∑ a ∈ A, (lovasz h (q + v a) + lovasz h (q - v a)) := by
  have hnn := lovasz_nonneg hn hu
  have hterm (a : ι) (_ : a ∈ A) : 0 ≤ lovasz h (q + v a) + lovasz h (q - v a) :=
    add_nonneg (hnn _) (hnn _)
  apply oriented_of_probes hs hn he hu hcard y (sum_nonneg hterm)
  intro i j _
  obtain ⟨a, ha, heq⟩ := exists_mem_eq_sup' hA (fun a => |v a i - v a j|)
  have hdiff := (le_abs_self _).trans ((hdom i j).trans_eq heq)
  have hbudget := single_le_sum hterm ha
  rw [abs_eq_max_neg, le_max_iff] at hdiff
  rcases hdiff with hp | hm
  · refine ⟨q + v a, ?_, (le_add_of_nonneg_right (hnn _)).trans hbudget⟩
    simp only [Pi.add_apply]
    linarith only [hp]
  · refine ⟨q - v a, ?_, (le_add_of_nonneg_left (hnn _)).trans hbudget⟩
    simp only [Pi.sub_apply]
    linarith only [hm]

/-- The paper's oriented comparison for a normalized real submodular table and
a base attaining the extension at the prescribed center. All threshold lengths,
pair witnesses and probe choices are discharged by the proof. -/
theorem oriented (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    {n : ℕ} (hcard : Fintype.card α ≤ n) (q y : α → ℝ)
    (hq : lovasz f q = ∑ i, q i * g i)
    (A : Finset ι) (hA : A.Nonempty) (v : ι → α → ℝ)
    (hdom : ∀ i j, |(y i - y j) - (q i - q j)| ≤ A.sup' hA (fun a => |v a i - v a j|)) :
    lovasz f y - (∑ i, y i * g i) ≤ (n : ℝ) ^ 2 * ∑ a ∈ A, centeredWidth f q (v a) := by
  rw [← lovasz_residual]
  simp_rw [width_eq_residual hq]
  exact oriented_residual (submodular_residual hf g) (residual_nonneg hg)
    (by simp [residual, he]) (residual_univ hg) hcard q y A hA v hdom

end

end SFM.Widths
