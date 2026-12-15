module

public import SFM.RepairTieExpected

/-!
# Recovering the actual live price at each occupied site

An embedding picks one birth label to index each live atom. The
padded table has identically zero marginal at every other index.
Its nonzero marginals are the live atom prices, with the birth rank
as the tie rule.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores SignBase CountSort
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq ι] [LinearOrder γ]
    {s : Scores α (Signs Z)} {t : Scores ι (Signs Z)}
    {g : α → α} {o : α → Option ι} {T b : ℕ}
    (u : ι ↪ α) (e : α ↪ γ) (p : ι → ℕ)

def via (u : ι ↪ α) (U : Finset α) := univ.filter fun i => u i ∈ U

omit [Fintype α] [DecidableEq ι] in
theorem mem_via (U : Finset α) (i : ι) : i ∈ via u U ↔ u i ∈ U := by
  simp [via]

omit [Fintype α] in
theorem via_insert (U : Finset α) (i : ι) : via u (insert (u i) U) = insert i (via u U) := by
  ext j
  simp only [mem_via, mem_insert, u.injective.eq_iff]

omit [DecidableEq ι] in
theorem via_prior (i : ι) : via u (prior e (u i)) = prior (u.trans e) i := by
  ext j
  rw [mem_via, mem_prior, mem_prior]
  rfl

theorem greedy_pull (F : Table ι) (i : ι) :
    greedyOn e (F ∘ via u) univ (u i) = greedyOn (u.trans e) F univ i := by
  change F (via u (insert (u i) (prior e (u i)))) - F (via u (prior e (u i))) = _
  rw [via_insert, via_prior]
  rfl

omit [DecidableEq ι] in
theorem greedy_ignored (F : Table ι) {a : α} (ha : a ∉ univ.map u) :
    greedyOn e (F ∘ via u) univ a = 0 := by
  have h : via u (insert a (prior e a)) = via u (prior e a) := by
    ext j
    have hn : u j ≠ a := fun h => ha (mem_map.mpr ⟨j,mem_univ _,h⟩)
    rw [mem_via, mem_insert, mem_via, or_iff_right hn]
  change F (via u (insert a (prior e a))) - F (via u (prior e a)) = _
  rw [h,sub_self]

omit [Fintype α] [DecidableEq α] in
theorem slice_prior {κ : Type} [LinearOrder κ] (r : ι ↪ κ) (i : ι) :
    slice p (p i) (prior r i) = prior (sorted r p) i := by
  ext j
  simp only [slice, mem_filter, mem_univ, true_and, mem_prior, sorted_lt]

omit [Fintype α] [DecidableEq α] in
theorem slice_insert {κ : Type} [LinearOrder κ] (r : ι ↪ κ) (i : ι) :
    slice p (p i) (insert i (prior r i)) = insert i (prior (sorted r p) i) := by
  rw [← slice_prior p r i]
  ext j
  by_cases he : j = i <;> simp [slice, he]

omit [Fintype α] [DecidableEq α] in
theorem greedy_part {κ : Type} [LinearOrder κ] (r : ι ↪ κ) (F : Table ι) {i : ι}
    (hi : p i = b) :
    greedyOn r (part p b F) univ i = greedyOn (sorted r p) F univ i := by
  subst b
  change part p (p i) F (insert i (prior r i)) - part p (p i) F (prior r i) = _
  rw [part, part, slice_prior, slice_insert, sub_sub_sub_cancel_right]
  rfl

theorem actual_table (hc : s.Collapse t T o) (hb : 0 < b) (ht : b < T)
    (hg : ∀ a i, o a = some i → g a = u i)
    (θ : ℝ) (proj : Finset α → Finset β) (f : Table β) :
    table g (live s θ b) proj f = part t.pos b (quotient s T o proj f) ∘ via u := by
  funext U
  exact eval_eq hc hb ht (V := via u U)
    (fun a i hi => by rw [mem_via, hg _ _ hi]) θ proj f

end
end SFM.Repair.Tie
