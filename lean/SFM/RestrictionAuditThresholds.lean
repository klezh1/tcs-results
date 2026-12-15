module

public import SFM.RestrictionAuditVisit
public import SFM.FiniteMenuLocal

/-!
# Physical addresses for the normalized local table

The list of threshold values includes both physical endpoints. In
particular a label with rounded value one may remain in the top cut, so
the empty local set deserves its own address. One extra threshold beyond
the number of distinct levels always suffices for both endpoints.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Slab Interleave FiniteMenu
open scoped Classical
noncomputable section

variable {γ α ι σ : Type} [Fintype γ] [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq γ] [DecidableEq α] [DecidableEq ι]
  (D : Layout α ι σ) (ρ : Labels γ α)

/-- Query the empty set and the cuts at the actual rounded levels,
including level zero when it occurs. -/
def cuts : Finset (Finset γ) :=
  insert (expand ρ ∅) ((univ.image D.q).image (fun t => expand ρ (D.cut t)))

def complete : Finset (Finset γ) :=
  cuts D ρ ∪ univ.image (fun s => expand ρ (D.start s)) ∪
    univ.image (fun s => expand ρ (D.start s ∪ D.region s))

theorem complete_card :
    (complete D ρ).card ≤ (univ.image D.q).card + 1 + 2 * Fintype.card σ := by
  have hc : (cuts D ρ).card ≤ (univ.image D.q).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  unfold complete
  rw [two_mul, ← add_assoc]
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hc (card_image_le.trans_eq card_univ)))
    (card_image_le.trans_eq card_univ))

theorem empty_mem : expand ρ ∅ ∈ complete D ρ :=
  mem_union_left _ (mem_union_left _ (mem_insert_self _ _))

theorem full_mem : expand ρ univ ∈ complete D ρ := by
  by_cases h : (univ.image D.q).Nonempty
  · let a := (univ.image D.q).min' h
    have he : D.cut a = univ := by
      have hh (i) : a ≤ D.q i := min'_le _ _ (mem_image_of_mem _ (mem_univ i))
      simpa [Layout.cut, hh] using D.full
    exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_image.mpr
      ⟨a, min'_mem _ h, by rw [he]⟩)))
  · have hl : D.order = [] := by
      by_contra hn
      obtain ⟨i, _⟩ := List.exists_mem_of_ne_nil _ hn
      exact h ⟨_, mem_image_of_mem _ (mem_univ i)⟩
    have he : (∅ : Finset α) = univ := by simpa [hl, Interleave.cover] using D.full
    rw [← he]
    exact empty_mem D ρ

theorem needed_subset : needed D ρ ⊆ complete D ρ := by
  refine union_subset_union (union_subset_union ?_ (Subset.refl _)) (Subset.refl _)
  intro U hU
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hU
  by_cases hm : t ∈ univ.image D.q
  · exact mem_insert_of_mem (mem_image_of_mem _ hm)
  have ht' := (mem_insert.mp ht).resolve_right fun hf => hm (mem_filter.mp hf).1
  subst t
  have hh (i) : ¬1 ≤ D.q i := fun hi => hm
    (mem_image.mpr ⟨i,mem_univ i,le_antisymm (D.hi i) hi⟩)
  have he : D.cut 1 = ∅ := by simp [Layout.cut, hh, Interleave.cover]
  rw [he]
  exact mem_insert_self _ _

theorem offset_known {l : List (Finset γ)} (h : ∀ U ∈ complete D ρ, U ∈ l) :
    (offset (some (expand ρ ∅))).Supported l := offset_paid (h _ (empty_mem D ρ))

/-- Available addresses pulled back to a list of local queries. This
only interprets the existing physical history. -/
def available (l : List (Finset γ)) : List (Finset α) :=
  (univ.filter fun S => expand ρ S ∈ l).toList

omit [DecidableEq α] in
theorem mem_available (l : List (Finset γ)) (S : Finset α) :
    S ∈ available ρ l ↔ expand ρ S ∈ l := by simp [available]

omit [DecidableEq α] in
theorem available_paid (l : List (Finset γ)) : ∀ S ∈ available ρ l, expand ρ S ∈ l :=
  fun S => (mem_available ρ l S).mp

end
end SFM.RestrictionAudit
