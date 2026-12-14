module

public import SFM.Discrete.Defs

/-!
# Comparing lattice curvatures on padded cubes

Expand both increments of a mixed difference into nested level indicators.
At each pair of levels, constant-shift invariance replaces the larger indicator
by the negative indicator of its complement. The remaining increments have
disjoint supports, so telescoping gives only nonnegative elementary curvatures.

The bilinear form `pairSum` tracks their multiplicities. The property `Controls`
stores a finite set of possible translations, independent of the function and
cube size. Testing both signs of the function gives the two bounds needed to
compare sums on nested cubes.
-/

@[expose] public section

namespace SFM.Discrete

open Finset

noncomputable section

variable {α ι : Type*}

private def mixed (h : (α → ℤ) → ℝ) (x d e : α → ℤ) : ℝ :=
  h (x + d + e) + h x - h (x + d) - h (x + e)

private theorem mixed_comm (h : (α → ℤ) → ℝ) (x d e : α → ℤ) :
    mixed h x d e = mixed h x e d := by
  unfold mixed
  rw [add_right_comm x d e]
  ring

private theorem mixed_neg_right (h : (α → ℤ) → ℝ) (x d e : α → ℤ) :
    mixed h x d (-e) = -mixed h (x - e) d e := by
  unfold mixed
  rw [sub_add_eq_add_sub, sub_add_cancel, sub_add_cancel]
  simp only [sub_eq_add_neg]
  ring

variable [Fintype α]

/-- Twice the weighted bilinear form, with both orders of each pair included. -/
private def pairSum (y : α → α → ℝ) (d e : α → ℤ) : ℝ :=
  ∑ i, ∑ j, (((d i - d j) * (e i - e j) : ℤ) : ℝ) * y i j

private theorem pairSum_comm (y : α → α → ℝ) (d e : α → ℤ) :
    pairSum y d e = pairSum y e d := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (d i - d j)]

private theorem pairSum_add (y : α → α → ℝ) (d e f : α → ℤ) :
    pairSum y (d + e) f = pairSum y d f + pairSum y e f := by
  simp only [pairSum, Pi.add_apply, add_sub_add_comm, add_mul, Int.cast_add,
    sum_add_distrib]

variable [DecidableEq α]

private theorem pairSum_units (y : α → α → ℝ) {i j : α} (hij : i ≠ j) :
    pairSum y (unitVec i) (-unitVec j) = y i j + y j i := by
  have hterm (k l : α) :
      (((unitVec i k - unitVec i l) * ((-unitVec j) k - (-unitVec j) l) : ℤ) : ℝ) *
          y k l =
        (if k = i then if l = j then y k l else 0 else 0) +
        (if k = j then if l = i then y k l else 0 else 0) := by
    by_cases hki : k = i
    · subst k
      by_cases hlj : l = j
      · subst l
        simp [unitVec, hij, hij.symm]
      · simp [unitVec, hij, hlj]
    by_cases hkj : k = j
    · subst k
      by_cases hli : l = i
      · subst l
        simp [unitVec, hij, hij.symm]
      · simp [unitVec, hij.symm, hli]
    by_cases hli : l = i
    · subst l
      simp [unitVec, hij, hki, hkj]
    · simp [unitVec, hki, hkj, hli]
  simp only [pairSum, hterm, sum_add_distrib]
  simp [sum_ite_irrel]

/-- A finite collection of elementary curvature bounds controls a mixed
difference with exactly the coefficients given by `pairSum`. -/
private def Controls (d e : α → ℤ) : Prop :=
  ∀ x : α → ℤ, ∃ S : Finset (α → ℤ), ∀ (h : (α → ℤ) → ℝ) (y : α → α → ℝ),
    Invariant h →
    (∀ z ∈ S, ∀ i j, i ≠ j → -mixed h z (unitVec i) (unitVec j) ≤ y i j) →
    2 * mixed h x d e ≤ pairSum y d e

variable {d e f : α → ℤ}

private theorem Controls.symm (hde : Controls d e) : Controls e d := by
  intro x
  obtain ⟨S, hS⟩ := hde x
  refine ⟨S, fun h y hinv hy => ?_⟩
  rw [mixed_comm, pairSum_comm]
  exact hS h y hinv hy

private theorem Controls.shift (hde : Controls d e) (c : ℤ) :
    Controls d (e + fun _ => c) := by
  intro x
  obtain ⟨S, hS⟩ := hde x
  refine ⟨S, fun h y hinv hy => ?_⟩
  have hconst (z : α → ℤ) : h (z + fun _ => c) = h z := hinv z c
  have hm : mixed h x d (e + fun _ => c) = mixed h x d e := by
    simp only [mixed, ← add_assoc, hconst]
  rw [hm]
  simp only [pairSum, Pi.add_apply, add_sub_add_right_eq_sub]
  exact hS h y hinv hy

private theorem Controls.add (hdf : Controls d f) (hef : Controls e f) :
    Controls (d + e) f := by
  intro x
  obtain ⟨S, hS⟩ := hdf x
  obtain ⟨T, hT⟩ := hef (x + d)
  refine ⟨S ∪ T, fun h y hinv hy => ?_⟩
  have hm : mixed h x (d + e) f = mixed h x d f + mixed h (x + d) e f := by
    simp only [mixed, ← add_assoc]
    ring
  rw [hm, mul_add, pairSum_add]
  exact add_le_add
    (hS h y hinv fun z hz => hy z (mem_union_left _ hz))
    (hT h y hinv fun z hz => hy z (mem_union_right _ hz))

private theorem controls_sum {β : Type*} (A : Finset β) (v : β → α → ℤ)
    (hv : ∀ a ∈ A, Controls (v a) e) : Controls (∑ a ∈ A, v a) e := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    intro x
    refine ⟨∅, fun h y _ _ => ?_⟩
    simp [mixed, pairSum]
  | @insert a A ha ih =>
    rw [sum_insert ha]
    exact (hv a (mem_insert_self _ _)).add (ih fun i hi => hv i (mem_insert_of_mem hi))

private theorem controls_units {i j : α} (hij : i ≠ j) :
    Controls (unitVec i) (-unitVec j) := by
  intro x
  refine ⟨{x - unitVec j}, fun h y _ hy => ?_⟩
  have hi := hy (x - unitVec j) (mem_singleton_self _) i j hij
  have hj := hy (x - unitVec j) (mem_singleton_self _) j i hij.symm
  rw [mixed_comm] at hj
  rw [pairSum_units y hij, mixed_neg_right]
  linarith only [hi, hj]

private def indicator (A : Finset α) : α → ℤ := ∑ i ∈ A, unitVec i

omit [Fintype α] in
private theorem indicator_apply (A : Finset α) (i : α) :
    indicator A i = if i ∈ A then 1 else 0 := by
  rw [indicator, Finset.sum_apply]
  simp only [unitVec, sum_ite_eq]

/-- Opposite unit steps arise by complementing the larger set. -/
private theorem controls_nested {A B : Finset α} (hAB : A ⊆ B) :
    Controls (indicator A) (indicator B) := by
  have hc : indicator B = (∑ j ∈ Bᶜ, -unitVec j) + (fun _ => 1) := by
    rw [sum_neg_distrib]
    change indicator B = -indicator Bᶜ + (fun _ => 1)
    funext i
    by_cases hi : i ∈ B <;> simp [indicator_apply, hi]
  rw [hc]
  apply Controls.shift
  apply controls_sum
  intro i hi
  apply Controls.symm
  apply controls_sum
  intro j hj
  apply Controls.symm
  exact controls_units fun heq => (mem_compl.mp hj) (heq ▸ hAB hi)

/-- Translating by the radius makes all coordinates nonnegative, including
when there are no labels. The layers are indexed from zero. -/
private theorem controls_self (d : α → ℤ) : Controls d d := by
  let r := radius d
  let n := fun i => (d i + (r : ℤ)).toNat
  let A := fun l : ℕ => univ.filter fun i => l < n i
  let v := fun l => indicator (A l)
  have hd : d = (∑ l ∈ range (2 * r), v l) + (fun _ => -(r : ℤ)) := by
    funext i
    have hi : (d i).natAbs ≤ r := le_radius d i
    have hn : n i ≤ 2 * r := by unfold n; omega
    have hfilter : (range (2 * r)).filter (fun l => l < n i) = range (n i) := by
      ext l
      simp only [mem_filter, mem_range]
      exact and_iff_right_of_imp fun h => h.trans_le hn
    rw [Pi.add_apply, Finset.sum_apply]
    simp only [v, indicator_apply, A, mem_filter, mem_univ,
      true_and, sum_boole, hfilter, card_range]
    unfold n
    omega
  have hp (k l : ℕ) : Controls (v k) (v l) := by
    rcases le_total l k with h | h
    · apply controls_nested
      exact fun i hi => mem_filter.mpr ⟨mem_univ i, h.trans_lt (mem_filter.mp hi).2⟩
    · apply Controls.symm
      apply controls_nested
      exact fun i hi => mem_filter.mpr ⟨mem_univ i, h.trans_lt (mem_filter.mp hi).2⟩
  rw [hd]
  apply Controls.shift
  apply Controls.symm
  apply Controls.shift
  apply controls_sum
  intro k _
  apply Controls.symm
  exact controls_sum _ _ fun l _ => hp l k

/-! ### Summing the translated inequalities -/

omit [Fintype α] in
private theorem mixed_nonpos {h : (α → ℤ) → ℝ} (hl : Lattice h)
    (x : α → ℤ) {i j : α} (hij : i ≠ j) :
    mixed h x (unitVec i) (unitVec j) ≤ 0 := by
  have hstep (k : α) :
      max (x k + unitVec i k) (x k + unitVec j k) = x k + unitVec i k + unitVec j k ∧
      min (x k + unitVec i k) (x k + unitVec j k) = x k := by
    by_cases hki : k = i
    · subst k
      simp only [unitVec, ↓reduceIte, ite_eq_right hij]
      omega
    · simp only [unitVec, ite_eq_right hki]
      split <;> omega
  have hsup : (x + unitVec i) ⊔ (x + unitVec j) = x + unitVec i + unitVec j :=
    funext fun k => (hstep k).1
  have hinf : (x + unitVec i) ⊓ (x + unitVec j) = x := funext fun k => (hstep k).2
  have hsub := hl (x + unitVec i) (x + unitVec j)
  rw [hsup, hinf] at hsub
  unfold mixed
  linarith only [hsub]

private theorem translate_le (u : (α → ℤ) → ℝ) (hu : ∀ x, 0 ≤ u x)
    (b c : ℕ) (z : α → ℤ) (hz : radius z ≤ c) :
    ∑ x ∈ cube α b, u (x + z) ≤ ∑ x ∈ cube α (b + c), u x := by
  have hinj : Set.InjOn (fun x => x + z) (cube α b) :=
    fun _ _ _ _ heq => add_right_cancel heq
  rw [← sum_image hinj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hu x)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  apply mem_cube.mpr
  intro i
  apply mem_span.mpr
  have hx' := abs_le.mp (mem_span.mp (mem_cube.mp hx i))
  have hz' := radius_le_iff.mp hz i
  rw [Pi.add_apply, abs_le]
  omega

private theorem le_translate (u : (α → ℤ) → ℝ) (hu : ∀ x, 0 ≤ u x)
    (b c : ℕ) (z : α → ℤ) (hz : radius z ≤ c) :
    ∑ x ∈ cube α b, u x ≤ ∑ x ∈ cube α (b + c), u (x + z) := by
  have hz' : radius (-z) ≤ c := by
    simpa only [radius, Pi.neg_apply, Int.natAbs_neg] using hz
  simpa only [neg_add_cancel_right] using
    translate_le (fun x => u (x + z)) (fun x => hu _) b c (-z) hz'

private def boxSum (h : (α → ℤ) → ℝ) (b : ℕ) (z : α → ℤ) : ℝ :=
  ∑ x ∈ cube α b, h (x + z)

private theorem boxSum_invariant {h : (α → ℤ) → ℝ} (hi : Invariant h) (b : ℕ) :
    Invariant (boxSum h b) := by
  intro z c
  apply sum_congr rfl
  intro x _
  have heq : x + (fun i => z i + c) = (fun i => (x + z) i + c) :=
    funext fun i => (add_assoc (x i) (z i) c).symm
  rw [heq, hi]

private theorem mixed_boxSum (h : (α → ℤ) → ℝ) (b : ℕ) (z d e : α → ℤ) :
    mixed (boxSum h b) z d e = ∑ x ∈ cube α b, mixed h (x + z) d e := by
  simp only [mixed, boxSum, ← add_assoc, sum_add_distrib, sum_sub_distrib]

private theorem mixed_boxSum_self (h : (α → ℤ) → ℝ) (b : ℕ) (d : α → ℤ) :
    mixed (boxSum h b) (-d) d d = ∑ x ∈ cube α b, central h x d := by
  rw [mixed_boxSum]
  apply sum_congr rfl
  intro x _
  simp only [mixed, central, neg_add_cancel_right, sub_eq_add_neg]
  ring

omit [Fintype α] [DecidableEq α] in
private theorem mixed_neg (h : (α → ℤ) → ℝ) (x d e : α → ℤ) :
    mixed (fun z => -h z) x d e = -mixed h x d e := by
  unfold mixed
  ring

omit [DecidableEq α] in
private theorem pairSum_neg (y : α → α → ℝ) (d e : α → ℤ) :
    pairSum (fun i j => -y i j) d e = -pairSum y d e := by
  simp only [pairSum, mul_neg, sum_neg_distrib]

private def cellSums (h : (α → ℤ) → ℝ) (b : ℕ) (i j : α) : ℝ :=
  ∑ x ∈ cube α b, -mixed h x (unitVec i) (unitVec j)

/-- A radius chosen solely from the direction works simultaneously for both
comparisons and all cube sizes. -/
private theorem cube_controls (d : α → ℤ) :
    ∃ r : ℕ, ∀ b c : ℕ, r ≤ c → ∀ h : (α → ℤ) → ℝ, Lattice h → Invariant h →
      2 * (∑ x ∈ cube α b, central h x d) ≤ pairSum (cellSums h (b + c)) d d ∧
      pairSum (cellSums h b) d d ≤ 2 * (∑ x ∈ cube α (b + c), central h x d) := by
  obtain ⟨S, hS⟩ := controls_self d (-d)
  refine ⟨S.sup radius, fun b c hc h hl hi => ?_⟩
  have hsmall (z) (hz : z ∈ S) : radius z ≤ c := (le_sup hz).trans hc
  constructor
  · rw [← mixed_boxSum_self]
    apply hS _ _ (boxSum_invariant hi b)
    intro z hz i j hij
    rw [mixed_boxSum, ← sum_neg_distrib]
    exact translate_le (fun x => -mixed h x (unitVec i) (unitVec j))
      (fun x => neg_nonneg.mpr (mixed_nonpos hl x hij)) b c z (hsmall z hz)
  · have hneg : Invariant (fun x => -boxSum h (b + c) x) := by
      intro x t
      exact congrArg Neg.neg (boxSum_invariant hi (b + c) x t)
    have hp := hS _ (fun i j => -cellSums h b i j) hneg (by
      intro z hz i j hij
      rw [mixed_neg, neg_le_neg_iff, mixed_boxSum, ← sum_neg_distrib]
      exact le_translate (fun x => -mixed h x (unitVec i) (unitVec j))
        (fun x => neg_nonneg.mpr (mixed_nonpos hl x hij)) b c z (hsmall z hz))
    rwa [mixed_neg, mixed_boxSum_self, pairSum_neg, mul_neg, neg_le_neg_iff] at hp

variable [Fintype ι]

omit [DecidableEq α] in
private theorem pairSum_le {W : ι → α → ℤ} (hd : Dominates d W)
    (y : α → α → ℝ) (hy : ∀ i j, i ≠ j → 0 ≤ y i j) :
    pairSum y d d ≤ ∑ a, pairSum y (W a) (W a) := by
  unfold pairSum
  rw [sum_comm (s := univ (α := ι))]
  apply sum_le_sum
  intro i _
  rw [sum_comm (s := univ (α := ι))]
  apply sum_le_sum
  intro j _
  by_cases hij : i = j
  · simp [hij]
  rw [← sum_mul, ← Int.cast_sum]
  apply mul_le_mul_of_nonneg_right _ (hy i j hij)
  exact Int.cast_le.mpr (by simpa only [sq] using hd i j)

/-- Pairwise domination of squared differences controls the central curvature
summed over a cube. The padding is uniform in both the radius and the table. -/
theorem curvature_bound (d : α → ℤ) (W : ι → α → ℤ) (hd : Dominates d W) :
    ∃ c : ℕ, ∀ (b : ℕ) (h : (α → ℤ) → ℝ), Lattice h → Invariant h →
      ∑ x ∈ cube α b, central h x d ≤
        ∑ a, ∑ x ∈ cube α (b + c), central h x (W a) := by
  obtain ⟨r, hr⟩ := cube_controls d
  choose s hs using fun a => cube_controls (W a)
  let t := univ.sup s
  refine ⟨r + t, fun b h hl hi => ?_⟩
  have hy (i j : α) (hij : i ≠ j) : 0 ≤ cellSums h (b + r) i j :=
    sum_nonneg fun x _ => neg_nonneg.mpr (mixed_nonpos hl x hij)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  calc
    _ ≤ pairSum (cellSums h (b + r)) d d := (hr b r le_rfl h hl hi).1
    _ ≤ ∑ a, pairSum (cellSums h (b + r)) (W a) (W a) := pairSum_le hd _ hy
    _ ≤ ∑ a, 2 * (∑ x ∈ cube α (b + r + t), central h x (W a)) :=
      sum_le_sum fun a ha => (hs a (b + r) t (le_sup ha) h hl hi).2
    _ = _ := by rw [← mul_sum, Nat.add_assoc]

end

end SFM.Discrete
