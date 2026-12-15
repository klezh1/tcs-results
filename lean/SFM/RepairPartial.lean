module

public import SFM.PriceTransportCount

/-!
# A partial sum of count-filtered greedy prices

Order by decreasing site, then by decreasing count. At each site met by
a prefix P and the count upper set, the selected elements contribute
one difference of prefix values. Its right endpoint is either the
stored count prefix at that site or P itself. The proof needs no
submodularity, no normalization and no hypothesis on the tie breaker.
-/

@[expose] public section
namespace SFM.Repair

open Finset CountSort Greedy SignBase
open scoped Classical
noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β] {r : ι ↪ β}
  {site k : ι → ℕ} {P : Finset ι}

def earlier (site : ι → ℕ) (t : ℕ) := univ.filter (fun j => t < site j)

def through (site k : ι → ℕ) (t c : ℕ) :=
  earlier site t ∪ ((univ.filter (fun j => t = site j)) ∩ CountSort.top k c)

def Initial (r : ι ↪ β) (P : Finset ι) : Prop :=
  ∀ i ∈ P, ∀ j, r j < r i → j ∈ P

omit [Fintype ι] [DecidableEq ι] in
theorem initial_compare {A B : Finset ι} (ha : Initial r A) (hb : Initial r B) :
    A ⊆ B ∨ B ⊆ A := by
  by_cases hh : A ⊆ B
  · exact Or.inl hh
  right
  obtain ⟨i, hi, hn⟩ := not_subset.mp hh
  intro j hj
  rcases lt_trichotomy (r j) (r i) with h | h | h
  · exact ha i hi j h
  · exact r.injective h ▸ hi
  · exact False.elim (hn (hb j hj i h))

omit [DecidableEq ι] in
theorem earlier_initial (hs : ∀ i j, r i < r j → site j ≤ site i) (t : ℕ) :
    Initial r (earlier site t) := by
  intro i hi j hj
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (hs j i hj)⟩

theorem through_initial (hs : ∀ i j, r i < r j → site j ≤ site i)
    (hk : ∀ i j, r i < r j → site i = site j → k j ≤ k i) (t c : ℕ) :
    Initial r (through site k t c) := by
  intro i hi j hj
  simp only [through, earlier, mem_union, mem_inter, mem_filter, mem_univ, true_and,
    CountSort.mem_top] at hi ⊢
  have h := hs j i hj
  by_cases he : site j = site i
  · have he' := hk j i hj he
    omega
  omega

theorem earlier_through (site k : ι → ℕ) (t : ℕ) :
    ∃ d, earlier site t = through site k t d := by
  let d := univ.sup k + 1
  have he : CountSort.top k d = ∅ := by
    ext i
    have hk : k i ≤ univ.sup k := le_sup (mem_univ _)
    rw [CountSort.mem_top]
    exact iff_of_false (by unfold d; omega) (notMem_empty _)
  exact ⟨d, by rw [through, he, inter_empty, union_empty]⟩

theorem partial_endpoint (hs : ∀ i j, r i < r j → site j ≤ site i)
    (hk : ∀ i j, r i < r j → site i = site j → k j ≤ k i)
    (hp : Initial r P) {t c : ℕ} (ht : t ∈ (P ∩ CountSort.top k c).image site) :
    let W := earlier site t ∪ ((P ∩ CountSort.top k c).filter (fun i => site i = t))
    W = P ∨ W = through site k t c := by
  have hsub : earlier site t ⊆ P := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    intro j hj
    have hlt := (mem_filter.mp hj).2
    apply hp i (mem_inter.mp hi).1 j
    rcases lt_trichotomy (r j) (r i) with h | h | h
    · exact h
    · have hh := r.injective h
      exact False.elim (hlt.ne (congrArg site hh.symm))
    exact False.elim (hlt.not_ge (hs i j h))
  let W := earlier site t ∪ ((P ∩ CountSort.top k c).filter (fun i => site i = t))
  have he : W = P ∩ through site k t c := by
    ext i
    have hi := @hsub i
    simp only [W, through, mem_union, mem_filter, mem_inter, mem_univ, true_and,
      show site i = t ↔ t = site i from eq_comm] at *
    tauto
  rcases initial_compare hp (through_initial hs hk t c) with h | h
  · exact Or.inl (he.trans (inter_eq_left.mpr h))
  · exact Or.inr (he.trans (inter_eq_right.mpr h))

theorem partial_difference (hs : ∀ i j, r i < r j → site j ≤ site i)
    (hk : ∀ i j, r i < r j → site i = site j → k j ≤ k i)
    (hp : Initial r P) {t c : ℕ} (ht : t ∈ (P ∩ CountSort.top k c).image site)
    (f : Finset ι → ℝ) :
    let T := (P ∩ CountSort.top k c).filter (fun i => site i = t)
    ∑ i ∈ T, greedyOn r f univ i = f (earlier site t ∪ T) - f (earlier site t) := by
  let T := (P ∩ CountSort.top k c).filter (fun i => site i = t)
  have he : Initial r (earlier site t ∪ T) := by
    rcases partial_endpoint hs hk hp ht with h | h
    · exact h.symm ▸ hp
    · exact h.symm ▸ through_initial hs hk t c
  have hd : Disjoint (earlier site t) T :=
    disjoint_left.mpr fun _ ha hb => (mem_filter.mp ha).2.ne (mem_filter.mp hb).2.symm
  have hh := greedyOn_prefix r f he
  rw [sum_union hd, greedyOn_prefix r f (earlier_initial hs t)] at hh
  change (∑ i ∈ T, greedyOn r f univ i) = _
  linarith only [hh]

end
end SFM.Repair
