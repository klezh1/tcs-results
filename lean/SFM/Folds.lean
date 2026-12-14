module

public import SFM.Lovasz
public import SFM.Interleave

/-!
# Measuring a fold on a finite threshold grid

At a right grid endpoint `t` the mask includes all scores equal to `t`.
It is constant on the preceding half-open cell. Its integration weight
is the exact distance to the preceding endpoint, with zero weight at the
minimum. The grid may contain arbitrary extra window and strip boundaries.
-/

@[expose] public section

namespace SFM.Folds

open Finset Widths Lovasz SignBase Greedy Interleave

noncomputable section

variable {α : Type*} {f : Finset α → ℝ} {g q φ : α → ℝ} {R : Finset ℝ}

/-- Four evaluations suffice to measure a mixed gap. -/
def gap [DecidableEq α] (f : Finset α → ℝ) (A B : Finset α) : ℝ :=
  f A + f B - f (A ∩ B) - f (A ∪ B)

section Gap
variable [DecidableEq α]

theorem gap_mass (f : Finset α → ℝ) (A B : Finset α) :
    gap f A B = mass f (A ∩ B) (A \ B) (B \ A) := by
  have ha : A ∩ B ∪ A \ B = A := by rw [union_comm, sdiff_union_inter]
  have hb : A ∩ B ∪ B \ A = B := by rw [inter_comm, union_comm, sdiff_union_inter]
  rw [gap, mass, ha, hb, union_sdiff_self_eq_union]

theorem gap_nonneg (hf : IsSubmodular f) (A B : Finset α) : 0 ≤ gap f A B := by
  unfold gap
  linarith only [hf A B]

theorem gap_residual (f : Finset α → ℝ) (g : α → ℝ) (A B : Finset α) :
    gap (Widths.residual f g) A B = gap f A B := by
  unfold gap Widths.residual
  linarith only [sum_union_inter (s₁ := A) (s₂ := B) (f := g)]

/-- Prefix contraction does not change a gap whose masks both have that prefix. -/
theorem gap_minor {σ : Type*} [DecidableEq σ] (e : σ ↪ α) (f : Finset α → ℝ)
    (P : Finset α) (A B : Finset σ) :
    gap (minor e f P) A B = gap f (P ∪ A.map e) (P ∪ B.map e) := by
  unfold gap minor
  rw [map_inter, map_union, union_inter_distrib_left, union_union_distrib_left]
  ring

end Gap

/-- Integrate a step profile on cells whose right endpoints are in `(l,t]`. -/
def sweep (R : Finset ℝ) (l t : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∑ y ∈ R with l < y ∧ y ≤ t, levelGap R y * F y

theorem sweep_add (R : Finset ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (F : ℝ → ℝ) : sweep R a c F = sweep R a b F + sweep R b c F := by
  have heq : R.filter (fun t => a < t ∧ t ≤ c) =
      R.filter (fun t => a < t ∧ t ≤ b) ∪ R.filter (fun t => b < t ∧ t ≤ c) := by
    ext t
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨ht, hat, htc⟩
      rcases le_or_gt t b with h | h
      · exact .inl ⟨ht, hat, h⟩
      · exact .inr ⟨ht, h, htc⟩
    · rintro (⟨ht, hat, htb⟩ | ⟨ht, hbt, htc⟩)
      · exact ⟨ht, hat, htb.trans hbc⟩
      · exact ⟨ht, hab.trans_lt hbt, htc⟩
  have hd : Disjoint (R.filter (fun t => a < t ∧ t ≤ b))
      (R.filter (fun t => b < t ∧ t ≤ c)) :=
    disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2.1.not_ge (mem_filter.mp h).2.2
  unfold sweep
  rw [heq, sum_union hd]

theorem sweep_const {l t : ℝ} (hl : l ∈ R) (ht : t ∈ R) (hlt : l ≤ t) (c : ℝ) :
    sweep R l t (fun _ => c) = (t - l) * c := by
  rw [sweep, ← sum_mul, sum_levelGap hl ht hlt]

/-- Absolute value applied coordinatewise. -/
def magnitude (φ : α → ℝ) : α → ℝ := fun i => |φ i|

/-- Subtracting a midpoint and choosing either sign leaves the width unchanged. -/
def Recenter (v φ : α → ℝ) : Prop :=
  ∃ c : ℝ, φ = (fun i => v i + c) ∨ φ = -(fun i => v i + c)

private theorem upper_abs_eq (q φ : α → ℝ) :
    q + magnitude φ = (q + φ) ⊔ (q - φ) := by
  funext i
  change q i + |φ i| = max (q i + φ i) (q i - φ i)
  rw [abs_eq_max_neg, add_max, ← sub_eq_add_neg]

private theorem lower_abs_eq (q φ : α → ℝ) :
    q - magnitude φ = (q + φ) ⊓ (q - φ) := by
  funext i
  change q i - |φ i| = min (q i + φ i) (q i - φ i)
  rw [abs_eq_max_neg, ← min_sub_sub_left, sub_neg_eq_add, min_comm]

/-- A common finite grid containing every breakpoint of both masks. -/
structure Grid (R : Finset ℝ) (q φ : α → ℝ) : Prop where
  nonempty : R.Nonempty
  plus (i : α) : q i + φ i ∈ R
  minus (i : α) : q i - φ i ∈ R

variable [Fintype α]

theorem canonical_grid (q φ : α → ℝ) :
    Grid (insert 0 (levels (q + φ) ∪ levels (q - φ))) q φ where
  nonempty := ⟨0, mem_insert_self _ _⟩
  plus i := mem_insert_of_mem (mem_union_left _ (mem_levels (q + φ) i))
  minus i := mem_insert_of_mem (mem_union_right _ (mem_levels (q - φ) i))

/-- The two residuals at a common threshold. -/
def energy (f : Finset α → ℝ) (g q φ : α → ℝ) (t : ℝ) : ℝ :=
  Widths.residual f g (upperSet (q + φ) t) + Widths.residual f g (upperSet (q - φ) t)

variable [DecidableEq α]

/-- The mixed-mass profile of the two simultaneous masks. -/
def profile (f : Finset α → ℝ) (q φ : α → ℝ) (t : ℝ) : ℝ :=
  gap f (upperSet (q + φ) t) (upperSet (q - φ) t)

private theorem full_grid (he : f ∅ = 0) (hne : R.Nonempty) (x : α → ℝ)
    (hx : ∀ i, x i ∈ R) :
    lovasz f x = R.min' hne * f univ + ∑ t ∈ R, levelGap R t * f (upperSet x t) := by
  rw [common_levels he x R (min'_mem _ hne) (fun i => min'_le _ _ (hx i)) hx]
  congr 1
  apply sum_subset (filter_subset _ _)
  intro t ht hn
  have hmin : t ≤ R.min' hne := le_of_not_gt fun h => hn (mem_filter.mpr ⟨ht, h⟩)
  have hgap : levelGap R t = 0 := by
    unfold levelGap
    apply dite_eq_right
    rintro ⟨s, hs⟩
    obtain ⟨hs', hst⟩ := mem_filter.mp hs
    exact hst.not_ge (hmin.trans (min'_le _ _ hs'))
  rw [hgap, zero_mul]

/-- The exact fold identity on any common refinement of the score grid. -/
theorem fold_identity (he : f ∅ = 0) (hgrid : Grid R q φ) :
    centeredWidth f q φ - centeredWidth f q (magnitude φ) =
      ∑ t ∈ R, levelGap R t * profile f q φ t := by
  have hp (i : α) : (q + φ) i ∈ R := hgrid.plus i
  have hm (i : α) : (q - φ) i ∈ R := hgrid.minus i
  have hsup (i : α) : ((q + φ) ⊔ (q - φ)) i ∈ R := by
    rcases le_total ((q + φ) i) ((q - φ) i) with h | h
    · simpa only [Pi.sup_apply, sup_eq_right.mpr h] using hm i
    · simpa only [Pi.sup_apply, sup_eq_left.mpr h] using hp i
  have hinf (i : α) : ((q + φ) ⊓ (q - φ)) i ∈ R := by
    rcases le_total ((q + φ) i) ((q - φ) i) with h | h
    · simpa only [Pi.inf_apply, inf_eq_left.mpr h] using hp i
    · simpa only [Pi.inf_apply, inf_eq_right.mpr h] using hm i
  have hu (t : ℝ) : upperSet ((q + φ) ⊔ (q - φ)) t =
      upperSet (q + φ) t ∪ upperSet (q - φ) t := by ext i; simp [le_max_iff]
  have hi (t : ℝ) : upperSet ((q + φ) ⊓ (q - φ)) t =
      upperSet (q + φ) t ∩ upperSet (q - φ) t := by ext i; simp [le_min_iff]
  rw [centeredWidth, centeredWidth, upper_abs_eq, lower_abs_eq,
    full_grid he hgrid.nonempty _ hp, full_grid he hgrid.nonempty _ hm,
    full_grid he hgrid.nonempty _ hsup, full_grid he hgrid.nonempty _ hinf]
  simp_rw [hu, hi, profile, gap, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

theorem fold_le (hf : IsSubmodular f) (he : f ∅ = 0) (q φ : α → ℝ) :
    centeredWidth f q (magnitude φ) ≤ centeredWidth f q φ := by
  rw [← sub_nonneg, fold_identity he (canonical_grid q φ)]
  exact sum_nonneg fun t _ => mul_nonneg (levelGap_nonneg _ _) (gap_nonneg hf _ _)

theorem recenter_width (he : f ∅ = 0) (q : α → ℝ) {v φ : α → ℝ} (hc : Recenter v φ) :
    centeredWidth f q φ = centeredWidth f q v := by
  obtain ⟨c, rfl | rfl⟩ := hc
  · exact width_translate he q v c
  · rw [width_even, width_translate he]

/-- Telescoping allows early stopping and includes the exact remaining width. -/
theorem fold_sum (he : f ∅ = 0) (q : α → ℝ) (n : ℕ) (v φ : ℕ → α → ℝ)
    (R : ℕ → Finset ℝ) (hc : ∀ k < n, Recenter (v k) (φ k))
    (hn : ∀ k < n, v (k+1) = magnitude (φ k)) (hgrid : ∀ k < n, Grid (R k) q (φ k)) :
    (∑ k ∈ range n, ∑ t ∈ R k, levelGap (R k) t * profile f q (φ k) t) =
      centeredWidth f q (v 0) - centeredWidth f q (v n) := by
  rw [← sum_range_sub' (fun k => centeredWidth f q (v k)) n]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [← fold_identity he (hgrid k hk'), hn k hk', recenter_width he q (hc k hk')]

/-- At the last mesh scale a constant output leaves no remaining width. -/
theorem full_fold_sum (he : f ∅ = 0) (q : α → ℝ) (n : ℕ) (v φ : ℕ → α → ℝ)
    (R : ℕ → Finset ℝ) (hc : ∀ k < n, Recenter (v k) (φ k))
    (hn : ∀ k < n, v (k+1) = magnitude (φ k)) (hgrid : ∀ k < n, Grid (R k) q (φ k))
    {c : ℝ} (hend : ∀ i, v n i = c) :
    (∑ k ∈ range n, ∑ t ∈ R k, levelGap (R k) t * profile f q (φ k) t) =
      centeredWidth f q (v 0) := by
  have hv : v n = fun i => (0 : α → ℝ) i + c := by funext i; simp [hend]
  rw [fold_sum he q n v φ R hc hn hgrid, hv, width_translate he, width_zero, sub_zero]

/-- In a window enlarged by the maximum displacement, the outside labels
in both masks are exactly the preceding prefix. The local profile therefore
equals the global one, including at a right grid endpoint. -/
theorem profile_minor {σ : Type*} [Fintype σ] [DecidableEq σ] (e : σ ↪ α)
    (f : Finset α → ℝ) (q φ : α → ℝ) {a d c t : ℝ} (hat : a < t) (htd : t ≤ d)
    (hφ : ∀ i, |φ i| ≤ c)
    (hwin : ∀ i, (∃ j, e j = i) ↔ a - c ≤ q i ∧ q i < d + c) :
    profile (minor e f (upperSet q (d + c))) (q ∘ e) (φ ∘ e) t = profile f q φ t := by
  have hmask (x : α → ℝ) (hx : ∀ i, q i - c ≤ x i ∧ x i ≤ q i + c) :
      upperSet q (d + c) ∪ (upperSet (x ∘ e) t).map e = upperSet x t := by
    ext i
    simp only [mem_union, mem_upperSet, mem_map, Function.comp_apply]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · linarith only [h, (hx i).1, htd]
      · exact hj
    · intro h
      rcases le_or_gt (d + c) (q i) with hi | hi
      · exact .inl hi
      · obtain ⟨j, rfl⟩ := (hwin i).mpr ⟨by linarith only [hat, h, (hx i).2], hi⟩
        exact .inr ⟨j, h, rfl⟩
  have hp (i : α) : q i - c ≤ (q + φ) i ∧ (q + φ) i ≤ q i + c := by
    rw [Pi.add_apply]
    constructor <;> linarith only [(abs_le.mp (hφ i)).1, (abs_le.mp (hφ i)).2]
  have hm (i : α) : q i - c ≤ (q - φ) i ∧ (q - φ) i ≤ q i + c := by
    rw [Pi.sub_apply]
    constructor <;> linarith only [(abs_le.mp (hφ i)).1, (abs_le.mp (hφ i)).2]
  rw [profile, gap_minor, profile]
  exact congrArg₂ (gap f) (hmask _ hp) (hmask _ hm)

/-- Nonnegative residuals on a window are paid for by the local width. -/
theorem window_energy (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (hgrid : Grid R q φ) (l t : ℝ) :
    sweep R l t (energy f g q φ) ≤ centeredWidth f q φ := by
  have h0 : Widths.residual f g ∅ = 0 := by simp [Widths.residual, he]
  rw [width_eq_residual hq, full_grid h0 hgrid.nonempty (q + φ) hgrid.plus,
    full_grid h0 hgrid.nonempty (q - φ) hgrid.minus, residual_univ hg, mul_zero, zero_add,
    zero_add, ← sum_add_distrib]
  simp_rw [← mul_add]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  exact fun t _ _ => mul_nonneg (levelGap_nonneg _ t)
    (add_nonneg (residual_nonneg hg _) (residual_nonneg hg _))

/-- Both comparisons for a local window at a retained fold, allowing
a sign change and a midpoint shift at every previous step. -/
theorem fold_local (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (n : ℕ) (v φ : ℕ → α → ℝ)
    (hc : ∀ k ≤ n, Recenter (v k) (φ k)) (hn : ∀ k < n, v (k+1) = magnitude (φ k))
    (hgrid : Grid R q (φ n)) (l t : ℝ) :
    sweep R l t (energy f g q (φ n)) ≤ centeredWidth f q (φ n) ∧
      centeredWidth f q (φ n) ≤ centeredWidth f q (v 0) := by
  refine ⟨window_energy he hg hq hgrid l t, ?_⟩
  rw [recenter_width he q (hc n le_rfl)]
  clear hgrid
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [hn n (Nat.lt_succ_self n)]
    apply (fold_le hf he q _).trans
    rw [recenter_width he q (hc n (Nat.le_succ _))]
    exact ih (fun k hk => hc k (hk.trans (Nat.le_succ _)))
      (fun k hk => hn k (hk.trans (Nat.lt_succ_self _)))

end

end SFM.Folds
