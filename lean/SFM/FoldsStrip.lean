module

public import SFM.Folds

/-!
# Two-threshold rectification on a sparse run

For a strip with endpoints `l < t`, the actual positive mask is weak at
`t` and the negative mask is strict at `l`. Thus both use the interior
limits and agree with the simultaneous masks on an elementary grid cell.
The proofs use tight prefixes of the original scores. A base maximizing at
the center is enough even when neither the center nor the field is injective.
-/

@[expose] public section

namespace SFM.Folds

open Finset Widths

noncomputable section

variable {α : Type*} {f : Finset α → ℝ} {g q φ : α → ℝ} {a d c l t θ : ℝ}

/-- Exterior labels have field value `c`. The other two scores cannot break
strictly inside this run. Splitting at further scores is always allowed. -/
structure Run (q φ : α → ℝ) (a d c : ℝ) : Prop where
  span : d - a ≤ 2 * c
  bound (i : α) : |φ i| ≤ c
  fixed (i : α) : φ i = c ∨
    ((q i + φ i ≤ a ∨ d ≤ q i + φ i) ∧ (q i - φ i ≤ a ∨ d ≤ q i - φ i))

section Sets

variable [DecidableEq α]

/-- Two simultaneous masks, after intersecting one with a tight prefix and
adjoining another tight prefix to the other. -/
structure Rectifies (P Q A B A' B' : Finset α) : Prop where
  shrink : A' = A ∩ Q
  grow : B' = B ∪ P
  lower : P ⊆ A'
  upper : B ⊆ Q

variable {P Q A B A' B' : Finset α}

theorem Rectifies.union_eq (h : Rectifies P Q A B A' B') : A' ∪ B' = (A ∪ B) ∩ Q := by
  rw [h.grow, union_comm B P, ← union_assoc, union_eq_left.mpr h.lower,
    h.shrink, union_inter_distrib_right, inter_eq_left.mpr h.upper]

theorem Rectifies.inter_eq (h : Rectifies P Q A B A' B') : A' ∩ B' = A ∩ B ∪ P := by
  rw [h.grow, inter_union_distrib_left, inter_eq_right.mpr h.lower, h.shrink,
    inter_assoc, inter_eq_right.mpr h.upper]

/-- The negative exclusive side stays fixed. The other exclusive side
can lose labels but cannot gain any. -/
theorem Rectifies.sides (h : Rectifies P Q A B A' B') :
    B' \ A' = B \ A ∧ A' \ B' ⊆ A \ B := by
  have ha : A' ⊆ A := h.shrink.subset.trans inter_subset_left
  have hb : B ⊆ B' := subset_union_left.trans h.grow.symm.subset
  constructor
  · ext i
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hi, hn⟩
      have hB : i ∈ B := (mem_union.mp (h.grow.subset hi)).resolve_right (fun hp => hn (h.lower hp))
      exact ⟨hB, fun hA => hn (h.shrink.symm.subset (mem_inter.mpr ⟨hA, h.upper hB⟩))⟩
    · rintro ⟨hi, hn⟩
      exact ⟨hb hi, fun hA => hn (ha hA)⟩
  · exact sdiff_subset_sdiff ha hb

/-- Submodularity alone makes the measured gap smaller. -/
theorem Rectifies.gap_le (h : Rectifies P Q A B A' B') (hf : IsSubmodular f) :
    gap f A' B' ≤ gap f A B := by
  have hp : P ⊆ A := h.lower.trans (h.shrink.subset.trans inter_subset_left)
  have hu : A ∪ ((A ∪ B) ∩ Q) = A ∪ B := by
    rw [union_inter_distrib_right, inter_eq_left.mpr h.upper, ← union_assoc,
      union_eq_left.mpr inter_subset_left]
  have hi : A ∩ ((A ∪ B) ∩ Q) = A' := by
    rw [← inter_assoc, inter_eq_left.mpr subset_union_left, h.shrink]
  have hu' : B ∪ (A ∩ B ∪ P) = B' := by
    rw [← union_assoc, union_eq_left.mpr inter_subset_right, h.grow]
  have hi' : B ∩ (A ∩ B ∪ P) = A ∩ B := by
    rw [inter_union_distrib_left, inter_eq_right.mpr inter_subset_right,
      union_eq_left.mpr (subset_inter (inter_subset_right.trans hp) inter_subset_left)]
  have h₁ := hf A ((A ∪ B) ∩ Q)
  have h₂ := hf B (A ∩ B ∪ P)
  rw [hu, hi] at h₁
  rw [hu', hi'] at h₂
  rw [gap, gap, h.union_eq, h.inter_eq]
  linarith only [h₁, h₂]

private theorem tight_inter {e : Finset α → ℝ} (hs : IsSubmodular e)
    (hn : ∀ S, 0 ≤ e S) (hQ : e Q = 0) (S : Finset α) : e (S ∩ Q) ≤ e S := by
  linarith only [hs S Q, hn (S ∪ Q), hQ]

private theorem tight_union {e : Finset α → ℝ} (hs : IsSubmodular e)
    (hn : ∀ S, 0 ≤ e S) (hP : e P = 0) (S : Finset α) : e (S ∪ P) ≤ e S := by
  linarith only [hs S P, hn (S ∩ P), hP]

/-- The gap loss is bounded by the sum of the two residual drops. -/
theorem Rectifies.error {e : Finset α → ℝ} (h : Rectifies P Q A B A' B')
    (hs : IsSubmodular e) (hn : ∀ S, 0 ≤ e S) (hP : e P = 0) (hQ : e Q = 0) :
    e A' ≤ e A ∧ e B' ≤ e B ∧
      gap e A B - gap e A' B' ≤ (e A - e A') + (e B - e B') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h.shrink]
    exact tight_inter hs hn hQ A
  · rw [h.grow]
    exact tight_union hs hn hP B
  · rw [gap, gap, h.inter_eq, h.union_eq]
    linarith only [tight_union hs hn hP (A ∩ B), tight_inter hs hn hQ (A ∪ B)]

end Sets

variable [Fintype α]

/-- The limit of the upper mask from the right of a threshold. -/
def above (x : α → ℝ) (l : ℝ) : Finset α := univ.filter fun i => l < x i

@[simp] theorem mem_above (x : α → ℝ) (l : ℝ) (i : α) :
    i ∈ above x l ↔ l < x i := by simp [above]

variable [DecidableEq α]

/-- Every set strictly separated by the center is tight for any supporting base.
This includes both choices of endpoint convention. -/
theorem separated_tight (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (S : Finset α)
    (hsep : ∀ i ∈ S, ∀ j ∈ Sᶜ, q j < q i) : Widths.residual f g S = 0 := by
  let h := Widths.residual f g
  have h0 : h ∅ = 0 := by simp [h, Widths.residual, he]
  have hcost : lovasz h q = 0 := by rw [lovasz_residual, hq, sub_self]
  have hne (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ Sᶜ) : i ≠ j :=
    fun hij => (hsep i hi j hj).ne (congrArg q hij.symm)
  have hcut := witness_cut_bound (submodular_residual hf g) (residual_nonneg hg)
    h0 (residual_univ hg) S (pairCut h)
    (fun i hi j hj => (pairCut_spec h (hne i hi j hj)).1)
  apply le_antisymm (hcut.trans _) (residual_nonneg hg _)
  apply sum_nonpos
  intro i hi
  apply sum_nonpos
  intro j hj
  have hpair := pair_le_lovasz (residual_nonneg hg) (residual_univ hg) q i j
  rw [hcost, max_eq_left (sub_nonneg.mpr (hsep i hi j hj).le)] at hpair
  exact nonpos_of_mul_nonpos_right hpair (sub_pos.mpr (hsep i hi j hj))

theorem upper_tight (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (t : ℝ) :
    Widths.residual f g (upperSet q t) = 0 := by
  apply separated_tight hf he hg hq
  simp only [mem_upperSet, mem_compl, not_le]
  exact fun _ hi _ hj => hj.trans_le hi

theorem above_tight (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (t : ℝ) :
    Widths.residual f g (above q t) = 0 := by
  apply separated_tight hf he hg hq
  simp only [mem_above, mem_compl, not_lt]
  exact fun _ hi _ hj => hj.trans_lt hi

/-! ### The actual masks and their errors -/

/-- At any threshold in the strip, intersect the positive mask with the
right prefix and add the left prefix to the negative mask. -/
theorem Run.rectifies (hr : Run q φ a d c) (hal : a ≤ l) (hlθ : l < θ)
    (hθt : θ ≤ t) (htd : t ≤ d) :
    Rectifies (above q (l + c)) (upperSet q (t - c))
      (upperSet (q + φ) θ) (upperSet (q - φ) θ)
      (upperSet (q + φ) t) (above (q - φ) l) := by
  constructor
  · ext i
    simp only [mem_upperSet, mem_inter, Pi.add_apply]
    constructor
    · intro hi
      exact ⟨hθt.trans hi, by linarith only [hi, (abs_le.mp (hr.bound i)).2]⟩
    · rintro ⟨hi, hq⟩
      rcases hr.fixed i with h | ⟨h | h, _⟩
      · linarith only [hq, h]
      · linarith only [hal, hlθ, hi, h]
      · exact htd.trans h
  · ext i
    simp only [mem_above, mem_union, mem_upperSet, Pi.sub_apply]
    constructor
    · intro hi
      rcases hr.fixed i with h | ⟨_, h | h⟩
      · exact .inr (by linarith only [hi, h])
      · linarith only [hal, hi, h]
      · exact .inl (hθt.trans (htd.trans h))
    · rintro (hi | hi)
      · exact hlθ.trans_le hi
      · linarith only [hi, (abs_le.mp (hr.bound i)).2]
  · intro i hi
    rw [mem_above] at hi
    rw [mem_upperSet, Pi.add_apply]
    rcases hr.fixed i with h | ⟨h | h, _⟩
    · linarith only [hi, h, hr.span, hal, htd]
    · linarith only [hi, h, (abs_le.mp (hr.bound i)).1, hal]
    · exact htd.trans h
  · intro i hi
    rw [mem_upperSet, Pi.sub_apply] at hi
    rw [mem_upperSet]
    rcases hr.fixed i with h | ⟨_, h | h⟩
    · linarith only [hi, h, hr.span, hal, hlθ, htd]
    · linarith only [hi, h, hal, hlθ]
    · linarith only [h, htd, (abs_le.mp (hr.bound i)).1]

/-- The measured gap, using only the two interior endpoint masks. -/
def measured (f : Finset α → ℝ) (q φ : α → ℝ) (l t : ℝ) : ℝ :=
  gap f (upperSet (q + φ) t) (above (q - φ) l)

/-- The two residual charges of the actual masks. -/
def charge (f : Finset α → ℝ) (g q φ : α → ℝ) (l t : ℝ) : ℝ :=
  Widths.residual f g (upperSet (q + φ) t) + Widths.residual f g (above (q - φ) l)

/-- Pointwise strip comparison, including nonnegativity of the measured
mass and the bound on the residual budget of the actual masks. -/
theorem strip (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i)
    (hr : Run q φ a d c) (hal : a ≤ l) (hlθ : l < θ) (hθt : θ ≤ t) (htd : t ≤ d) :
    0 ≤ measured f q φ l t ∧
    0 ≤ profile f q φ θ - measured f q φ l t ∧
    profile f q φ θ - measured f q φ l t ≤ energy f g q φ θ - charge f g q φ l t ∧
    charge f g q φ l t ≤ energy f g q φ θ := by
  have h := hr.rectifies hal hlθ hθt htd
  obtain ⟨hA, hB, herr⟩ := h.error (submodular_residual hf g) (residual_nonneg hg)
    (above_tight hf he hg hq _) (upper_tight hf he hg hq _)
  refine ⟨gap_nonneg hf _ _, sub_nonneg.mpr (h.gap_le hf), ?_, add_le_add hA hB⟩
  rw [gap_residual, gap_residual] at herr
  unfold profile measured energy charge
  linarith only [herr]

/-- A negative-exclusive label and a positive-exclusive label of the
actual masks have strictly opposite signs and controlled score difference. -/
theorem strip_opposite (hr : Run q φ a d c) (hal : a ≤ l) (hlt : l < t) (htd : t ≤ d)
    {i j : α} (hi : i ∈ above (q - φ) l \ upperSet (q + φ) t)
    (hj : j ∈ upperSet (q + φ) t \ above (q - φ) l) :
    φ i < 0 ∧ 0 < φ j ∧ |q i - q j| ≤ |φ i - φ j| := by
  have h := hr.rectifies hal hlt le_rfl htd
  rw [h.sides.1] at hi
  have hj' := h.sides.2 hj
  simp only [mem_sdiff, mem_upperSet, Pi.add_apply, Pi.sub_apply, not_le] at hi hj'
  have hneg : φ i < 0 := by linarith only [hi.1, hi.2]
  have hpos : 0 < φ j := by linarith only [hj'.1, hj'.2]
  refine ⟨hneg, hpos, ?_⟩
  rw [abs_of_neg (sub_neg.mpr (hneg.trans hpos)), abs_le]
  constructor <;> linarith only [hi.1, hi.2, hj'.1, hj'.2]

/-! ### Monotonicity and elementary cells -/

/-- The positive residual decreases as the threshold increases in a run. -/
theorem plus_mono (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (hr : Run q φ a d c)
    (hal : a < l) (hlt : l ≤ t) (htd : t ≤ d) :
    Widths.residual f g (upperSet (q + φ) t) ≤ Widths.residual f g (upperSet (q + φ) l) := by
  have hm : upperSet (q + φ) t = upperSet (q + φ) l ∩ upperSet q (t - c) := by
    ext i
    simp only [mem_upperSet, mem_inter, Pi.add_apply]
    constructor
    · intro hi
      exact ⟨hlt.trans hi, by linarith only [hi, (abs_le.mp (hr.bound i)).2]⟩
    · rintro ⟨hi, hqi⟩
      rcases hr.fixed i with h | ⟨h | h, _⟩
      · linarith only [h, hqi]
      · linarith only [hi, hal, h]
      · exact htd.trans h
  rw [hm]
  exact tight_inter (submodular_residual hf g) (residual_nonneg hg) (upper_tight hf he hg hq _) _

/-- The negative residual increases as the threshold increases in a run. -/
theorem minus_mono (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (hr : Run q φ a d c)
    (hal : a < l) (hlt : l ≤ t) (htd : t ≤ d) :
    Widths.residual f g (upperSet (q - φ) l) ≤ Widths.residual f g (upperSet (q - φ) t) := by
  have hm : upperSet (q - φ) l = upperSet (q - φ) t ∪ upperSet q (l + c) := by
    ext i
    simp only [mem_upperSet, mem_union, Pi.sub_apply]
    constructor
    · intro hi
      rcases hr.fixed i with h | ⟨_, h | h⟩
      · exact .inr (by linarith only [hi, h])
      · linarith only [hi, hal, h]
      · exact .inl (htd.trans h)
    · rintro (hi | hi)
      · exact hlt.trans hi
      · linarith only [hi, (abs_le.mp (hr.bound i)).2]
  rw [hm]
  exact tight_union (submodular_residual hf g) (residual_nonneg hg) (upper_tight hf he hg hq _) _

/-- The right limit of the negative residual dominates its value at any
interior breakpoint. No such comparison is assumed at the run endpoint. -/
theorem minus_right_limit (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (hr : Run q φ a d c) (hat : a < t) (htd : t < d) :
    Widths.residual f g (upperSet (q - φ) t) ≤ Widths.residual f g (above (q - φ) t) := by
  have hm : upperSet (q - φ) t = above (q - φ) t ∪ upperSet q (t + c) := by
    ext i
    simp only [mem_upperSet, mem_union, mem_above, Pi.sub_apply]
    constructor
    · intro hi
      rcases hr.fixed i with h | ⟨_, h | h⟩
      · exact .inr (by linarith only [hi, h])
      · linarith only [hi, hat, h]
      · exact .inl (htd.trans_le h)
    · rintro (hi | hi)
      · exact hi.le
      · linarith only [hi, (abs_le.mp (hr.bound i)).2]
  rw [hm]
  exact tight_union (submodular_residual hf g) (residual_nonneg hg) (upper_tight hf he hg hq _) _

omit [DecidableEq α] in
/-- On a single grid cell the two actual masks are exactly the simultaneous
masks. All scores equal to a boundary are treated on the correct side. -/
theorem Grid.cell_masks {R : Finset ℝ} (hgrid : Grid R q φ)
    (hcell : ∀ s ∈ R, l < s → t ≤ s) (hlθ : l < θ) (hθt : θ ≤ t) :
    upperSet (q + φ) θ = upperSet (q + φ) t ∧ upperSet (q - φ) θ = above (q - φ) l := by
  constructor
  · ext i
    simp only [mem_upperSet, Pi.add_apply]
    exact ⟨fun h => hcell _ (hgrid.plus i) (hlθ.trans_le h), fun h => hθt.trans h⟩
  · ext i
    simp only [mem_upperSet, mem_above, Pi.sub_apply]
    exact ⟨fun h => hlθ.trans_le h, fun h => hθt.trans (hcell _ (hgrid.minus i) h)⟩

end

end SFM.Folds
