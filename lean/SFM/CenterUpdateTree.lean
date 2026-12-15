module

public import SFM.CenterUpdateSlab

/-!
# The treatment graph of a slab

Grow a tree by adjoining one vertex at a time. A maximal tree is
separated from all the remaining vertices, so deleting it and repeating
constructs the full partition, including isolated vertices. The size and
diameter estimates concern these actual chosen trees.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset Layers Pressure
open scoped Classical
noncomputable section

variable {α : Type*} [DecidableEq α]
    {d : α → α → ℝ} {τ : ℝ} {A V : Finset α}

structure Tree (d : α → α → ℝ) (τ : ℝ) (A : Finset α) where
  member : A.Nonempty
  E : Finset (α × α)
  count : E.card + 1 ≤ A.card
  spans : Spans A E
  edges : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A ∧ d e.1 e.2 ≤ τ
  diam : ∀ i ∈ A, ∀ j ∈ A, d i j ≤ ((A.card : ℝ) - 1) * τ

namespace Tree

def single (hd : IsPseudometric d) (τ : ℝ) (i : α) : Tree d τ {i} where
  member := singleton_nonempty _
  E := ∅
  count := by simp
  spans := by
    intro T ht hn he
    obtain ⟨j,hj⟩ := hn
    have := mem_singleton.mp (ht hj)
    subst j
    exact (he (Subset.antisymm ht (singleton_subset_iff.mpr hj))).elim
  edges := by simp
  diam := by simp [hd.self]

theorem spans_adjoin {E : Finset (α × α)} (he : Spans A E)
    {x y : α} (hx : x ∈ A) :
    Spans (insert y A) (insert (x,y) E) := by
  intro T ht hn hne
  rcases (T ∩ A).eq_empty_or_nonempty with h | h
  · obtain ⟨z,hz⟩ := hn
    have hout : ∀ a ∈ T, a ∉ A := fun a ha hb =>
      notMem_empty a (h ▸ mem_inter.mpr ⟨ha,hb⟩)
    have hzy := (mem_insert.mp (ht hz)).resolve_right (hout z hz)
    subst z
    exact ⟨(x,y),mem_insert_self ..,Or.inr ⟨hz,
      mem_sdiff.mpr ⟨mem_insert_of_mem hx, fun ha => hout x ha hx⟩⟩⟩
  by_cases ha : T ∩ A = A
  · have ha' : A ⊆ T := inter_eq_right.mp ha
    have hyt : y ∉ T := fun hy' => hne (Subset.antisymm ht (insert_subset hy' ha'))
    exact ⟨(x,y),mem_insert_self ..,Or.inl ⟨ha' hx,mem_sdiff.mpr ⟨mem_insert_self ..,hyt⟩⟩⟩
  obtain ⟨e,he',hc⟩ := he (T ∩ A) inter_subset_right h ha
  have hh {a : α} (ha : a ∈ A \ (T ∩ A)) : a ∈ insert y A \ T := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_insert_of_mem h₁,fun h₃ => h₂ (mem_inter.mpr ⟨h₃,h₁⟩)⟩
  refine ⟨e,mem_insert_of_mem he',?_⟩
  rcases hc with hc | hc
  · exact Or.inl ⟨(mem_inter.mp hc.1).1,hh hc.2⟩
  · exact Or.inr ⟨(mem_inter.mp hc.1).1,hh hc.2⟩

def adjoin (T : Tree d τ A) (hd : IsPseudometric d) (hτ : 0 ≤ τ)
    {x y : α} (hx : x ∈ A) (hy : y ∉ A) (hxy : d x y ≤ τ) :
    Tree d τ (insert y A) where
  member := insert_nonempty _ _
  E := insert (x,y) T.E
  count := by
    rw [card_insert_of_notMem hy]
    exact Nat.succ_le_succ ((card_insert_le ..).trans T.count)
  spans := spans_adjoin T.spans hx
  edges := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨mem_insert_of_mem hx,mem_insert_self ..,hxy⟩
    obtain ⟨ha,hb,hc⟩ := T.edges e he
    exact ⟨mem_insert_of_mem ha,mem_insert_of_mem hb,hc⟩
  diam := by
    intro i hi j hj
    rw [card_insert_of_notMem hy]
    push_cast
    rw [add_sub_cancel_right]
    have hh (a : α) (ha : a ∈ A) : d a y ≤ (A.card : ℝ) * τ := by
      linarith only [hd.triangle a x y, T.diam a ha x hx, hxy]
    rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
    · rw [hd.self]
      positivity
    · rw [hd.symm]
      exact hh _ hj'
    · exact hh _ hi'
    · linarith only [T.diam _ hi' _ hj',hτ]

/-- Any maximum-cardinality growable tree is isolated. -/
theorem separated (hd : IsPseudometric d) (hτ : 0 ≤ τ) (hV : V.Nonempty) :
    ∃ A ⊆ V, Nonempty (Tree d τ A) ∧ ∀ i ∈ A, ∀ j ∈ V \ A, τ < d i j := by
  obtain ⟨x,hx⟩ := hV
  let candidates := V.powerset.filter fun B => Nonempty (Tree d τ B)
  have h : {x} ∈ candidates := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),⟨single hd τ x⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image candidates card ⟨_,h⟩
  obtain ⟨hsub,⟨T⟩⟩ := mem_filter.mp hB
  have hsub' := mem_powerset.mp hsub
  refine ⟨B,hsub',⟨T⟩,fun i hi j hj => ?_⟩
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  by_contra! hh
  have h' : insert j B ∈ candidates := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hj hsub'),⟨T.adjoin hd hτ hi hj' hh⟩⟩
  have hn := hmax _ h'
  rw [card_insert_of_notMem hj'] at hn
  omega

end Tree

/-- Components for the labels in one slab, with an explicit tree
certificate on each member. -/
structure Forest (d : α → α → ℝ) (τ : ℝ) (V : Finset α) where
  parts : Finset (Finset α)
  sub : ∀ A ∈ parts, A ⊆ V
  full : ∀ i ∈ V, ∃ A ∈ parts, i ∈ A
  tree : ∀ A ∈ parts, Tree d τ A
  apart : ∀ A ∈ parts, ∀ B ∈ parts, A ≠ B → ∀ i ∈ A, ∀ j ∈ B, τ < d i j

namespace Forest

theorem exists_partition (hd : IsPseudometric d) (hτ : 0 ≤ τ) (V : Finset α) :
    Nonempty (Forest d τ V) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hn
    · exact ⟨⟨∅,by simp,by simp,fun _ h => (notMem_empty _ h).elim,by simp⟩⟩
    obtain ⟨A,ha,⟨T⟩,hs⟩ := Tree.separated hd hτ hn
    have hl : V \ A ⊂ V := by
      obtain ⟨i,hi⟩ := T.member
      exact ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh (ha hi))).2 hi⟩
    obtain ⟨F⟩ := ih _ hl
    refine ⟨⟨insert A F.parts,?_,?_,?_,?_⟩⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact ha
      · exact (F.sub B hB).trans sdiff_subset
    · intro i hi
      by_cases h : i ∈ A
      · exact ⟨A,mem_insert_self ..,h⟩
      obtain ⟨B,hb,hi'⟩ := F.full i (mem_sdiff.mpr ⟨hi,h⟩)
      exact ⟨B,mem_insert_of_mem hb,hi'⟩
    · intro B hB
      by_cases hh : B = A
      · subst B
        exact T
      · exact F.tree B ((mem_insert.mp hB).resolve_left hh)
    · intro B hB C hC hne i hi j hj
      rcases mem_insert.mp hB with rfl | hB <;> rcases mem_insert.mp hC with rfl | hC
      · exact (hne rfl).elim
      · exact hs i hi j (F.sub _ hC hj)
      · rw [hd.symm]
        exact hs j hj i (F.sub _ hB hi)
      · exact F.apart B hB C hC hne i hi j hj

theorem disjoint (F : Forest d τ V) (hd : IsPseudometric d) (hτ : 0 ≤ τ)
    {A B : Finset α} (ha : A ∈ F.parts) (hb : B ∈ F.parts) (hn : A ≠ B) : Disjoint A B := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have hh := F.apart A ha B hb hn i hi i hj
  rw [hd.self] at hh
  exact not_lt_of_ge hτ hh

theorem diameter (F : Forest d τ V) (hτ : 0 ≤ τ) {k : ℝ} (hk : (V.card : ℝ) ≤ k)
    {A : Finset α} (ha : A ∈ F.parts) {i j : α} (hi : i ∈ A) (hj : j ∈ A) :
    d i j ≤ k * τ := by
  refine ((F.tree A ha).diam i hi j hj).trans (mul_le_mul_of_nonneg_right ?_ hτ)
  exact (sub_le_self _ zero_le_one).trans
    ((Nat.cast_le.mpr (card_le_card (F.sub A ha))).trans hk)

end Forest
end
end SFM.CenterUpdate
