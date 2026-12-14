module

public import SFM.CompetitorOrdering

/-!
# From the layout to the endpoint loss bound

The measured width of each individual minor bounds the width in its
quotient. Conditions on the two endpoint scores of each atom suffice for
all independent masks at once. The within-slab cost uses the actual span.
-/

@[expose] public section

namespace SFM.Competitor

open Finset Interleave Slab Widths

noncomputable section

variable {α ι β σ : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {r : α ↪ β} {D : Layout α ι σ}

/-- The quotient prefix immediately before the slab. -/
def preceding (D : Layout α ι σ) (s : σ) : Finset ι := (D.interval s).choose.toFinset

/-- The quotient prefix that includes the slab. -/
def including (D : Layout α ι σ) (s : σ) : Finset ι :=
  preceding D s ∪ (D.atoms s).toFinset

private theorem preceding_eq (D : Layout α ι σ) (s : σ) :
    (preceding D s).biUnion D.A = D.start s := by
  obtain ⟨_, _, he⟩ := (D.interval s).choose_spec
  rw [he]
  ext x
  simp [preceding, Slab.mem_cover_iff]

theorem slab_indices (D : Layout α ι σ) (s : σ) :
    including D s \ preceding D s = (D.atoms s).toFinset := by
  obtain ⟨c, hc, _⟩ := (D.interval s).choose_spec
  have hd := D.nodup
  rw [hc, List.nodup_append] at hd
  ext i
  by_cases h : i ∈ D.atoms s
  · have hn : i ∉ (D.interval s).choose :=
      fun hi => hd.2.2 i hi i (List.mem_append.mpr (.inl h)) rfl
    rw [mem_sdiff, including, mem_union, preceding, List.mem_toFinset, List.mem_toFinset]
    exact ⟨fun _ => h, fun _ => ⟨.inr h, hn⟩⟩
  · simp [including, h]

/-- The measured whole-atom width controls every quotient cut on this interval. -/
theorem visit_width (V : Visit D r) (s : σ) :
    WidthCap (table D.A V.f) (preceding D s) (including D s) (V.L s) := by
  intro S hs ht
  let F := S \ preceding D s
  let G := including D s \ S
  have hcover : F ∪ G = (D.atoms s).toFinset := by
    rw [← slab_indices]
    ext i
    by_cases hi : i ∈ S
    · simp [F, G, hi, ht hi]
    · have hn : i ∉ preceding D s := fun h => hi (hs h)
      simp [F, G, hi, hn]
  have he : F.biUnion D.A ∪ G.biUnion D.A = cover D.A (D.atoms s) := by
    rw [← union_biUnion, hcover]
    ext x
    simp [Slab.mem_cover_iff]
  have hcut : Cut D.A (D.atoms s) (F.biUnion D.A) (G.biUnion D.A) := by
    refine ⟨he, ?_, ?_⟩
    · rw [disjoint_biUnion_left]
      intro i hi
      rw [disjoint_biUnion_right]
      intro j hj
      exact (partition_of_perm D (.refl _)).separate i j fun h =>
        (mem_sdiff.mp hj).2 (h ▸ (mem_sdiff.mp hi).1)
    · intro i hi
      have hmem : i ∈ F ∪ G := hcover.symm ▸ List.mem_toFinset.mpr hi
      rcases mem_union.mp hmem with hi | hi
      · exact .inl (fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩)
      · exact .inr (fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩)
  have hleft : S.biUnion D.A = D.start s ∪ F.biUnion D.A := by
    rw [← preceding_eq, ← union_biUnion, union_sdiff_of_subset hs]
  have hright : (including D s).biUnion D.A =
      D.start s ∪ F.biUnion D.A ∪ G.biUnion D.A := by
    rw [← hleft, ← union_biUnion, union_sdiff_of_subset ht]
  unfold table
  rw [hleft, hright, union_biUnion, preceding_eq]
  exact V.widths s _ _ hcut

/-! ### Score inequalities uniform in the endpoint mask -/

omit [Fintype ι] in
private theorem endpoint_between {a u : ι → ℝ} (hau : ∀ i, a i ≤ u i)
    (R : Finset ι) (i : ι) : a i ≤ endpoint a u R i ∧ endpoint a u R i ≤ u i := by
  unfold endpoint
  split
  · exact ⟨hau i, le_rfl⟩
  · exact ⟨le_rfl, hau i⟩

/-- Across a boundary, the minimum separation is positive and the maximum
possible score gap is controlled by the gap between comparison centers. -/
def BoundaryGap (a u q : ι → ℝ) (C : ℝ) (B : Finset ι) : Prop :=
  ∀ i ∈ B, ∀ j ∉ B, u j < a i ∧ u i - a j ≤ C * (q i - q j)

/-- Endpoint data before choosing a mask. The comparison center is constant
on each treated slab and the true scores lie in its indicated range. -/
structure RangeOrder (P U : σ → Finset ι) (a u q : ι → ℝ) (C : ℝ)
    (mid lo hi : σ → ℝ) : Prop where
  start : ∀ s, BoundaryGap a u q C (P s)
  stop : ∀ s, BoundaryGap a u q C (U s)
  across : ∀ i j, a j ≤ u i → u i - a j ≤ C * (q i - q j) ∨
    ∃ s, (i ∈ U s ∧ i ∉ P s) ∧ (j ∈ U s ∧ j ∉ P s)
  span : ∀ s, lo s ≤ hi s
  inside : ∀ s i, i ∈ U s → i ∉ P s → q i = mid s ∧ lo s ≤ a i ∧ u i ≤ hi s

variable {P U : σ → Finset ι} {a u q : ι → ℝ} {C : ℝ} {mid lo hi : σ → ℝ}

omit [Fintype ι] in
private theorem boundary_mask {B : Finset ι} (hb : BoundaryGap a u q C B)
    (hau : ∀ i, a i ≤ u i) (R : Finset ι) :
    BoundaryOrder (endpoint a u R) (fun i => C * q i - endpoint a u R i) B := by
  intro i hi j hj
  obtain ⟨hsep, hgap⟩ := hb i hi j hj
  obtain ⟨hil, hih⟩ := endpoint_between hau R i
  obtain ⟨hjl, hjh⟩ := endpoint_between hau R j
  exact ⟨hjh.trans_lt (hsep.trans_le hil), by linarith only [hgap, hih, hjl]⟩

omit [Fintype ι] in
theorem RangeOrder.mask (ho : RangeOrder P U a u q C mid lo hi)
    (hau : ∀ i, a i ≤ u i) (R : Finset ι) :
    SlabOrder P U (endpoint a u R) (fun i => C * q i - endpoint a u R i)
      (fun s => C * mid s - hi s) (fun s => C * mid s - lo s) := by
  refine ⟨fun s => boundary_mask (ho.start s) hau R, fun s => boundary_mask (ho.stop s) hau R,
    ?_, fun s => sub_le_sub_left (ho.span s) _, ?_⟩
  · intro i j hr hw
    have hi' := (endpoint_between hau R i).2
    have hj' := (endpoint_between hau R j).1
    refine (ho.across i j (hj'.trans (hr.trans hi'))).resolve_left ?_
    intro hgap
    linarith only [hw, hgap, hi', hj']
  · intro s i hu hp
    obtain ⟨he, hl, hh⟩ := ho.inside s i hu hp
    obtain ⟨hil, hih⟩ := endpoint_between hau R i
    rw [he]
    exact ⟨sub_le_sub_left (hih.trans hh) _, sub_le_sub_left (hl.trans hil) _⟩

variable [Fintype σ]

/-- A measured visit and any lifted order. Each slab is charged its own
true endpoint span, with no term for the singletons outside the slabs. -/
theorem visit_endpoint_loss (V : Visit D r) {l : List ι} (hl : l.Perm D.order)
    {b : α → ℝ} (hb : IsLift D.A r V.f b ∅ l)
    (ho : RangeOrder (preceding D) (including D) a u q C mid lo hi)
    (hau : ∀ i, a i ≤ u i) (hC : 0 ≤ C) (R : Finset ι) :
    Transport.loss (table D.A V.f) (endpoint a u R) (totals D.A b) ≤
      C * Transport.loss (table D.A V.f) q (totals D.A b) +
        ∑ s, (hi s - lo s) * V.L s := by
  have hp := partition_of_perm D hl
  have hf := table_submodular D.A V.submodular hp.separate
  have he : table D.A V.f ∅ = 0 := by simp [table, V.normalized]
  have hy := table_isBase D.A hp
    (lift_isBase D.A r V.submodular V.normalized (hp.pairwise D.A) hp.full hb)
  apply (endpoint_loss hf he hy q hC (ho.mask hau R) (visit_width V) V.width_nonneg).trans_eq
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end
end SFM.Competitor
