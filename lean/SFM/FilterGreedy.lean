module

public import SFM.FilterRetained

/-!
# Greedy extension of a prescribed matching

The additions form a separate list. This lets a later accounting proof
charge only the newly issued registrations while retaining every old
edge that has not yet qualified for retirement.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L : Type*} {V W : Finset L} {M : List (L × L)}

def touched (M : List (L × L)) := M.toFinset.biUnion ends

theorem touches (M : List (L × L)) (x : L) :
    x ∈ touched M ↔ ∃ k, Crossing.Adjacent M x k := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, he, hx⟩ := mem_biUnion.mp h
    simp only [List.mem_toFinset] at he
    simp only [ends, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨j, .inl he⟩
    · exact ⟨i, .inr he⟩
  · rintro ⟨k, hk | hk⟩
    · exact mem_biUnion.mpr ⟨(x,k), List.mem_toFinset.mpr hk, by simp [ends]⟩
    · exact mem_biUnion.mpr ⟨(k,x), List.mem_toFinset.mpr hk, by simp [ends]⟩

theorem touched_subset (h : Crossing.Matching V M) : touched M ⊆ V := by
  intro x hx
  obtain ⟨k, e | e⟩ := (touches M x).mp hx
  · exact (h.ends e).1
  · exact (h.ends e).2.1

theorem touched_cons (i j : L) (M : List (L × L)) :
    touched ((i,j) :: M) = insert i (insert j (touched M)) := by
  ext x
  simp [touched, ends]

theorem shrink (h : Crossing.Matching V M) (hw : touched M ⊆ W) :
    Crossing.Matching W M := by
  induction h generalizing W with
  | nil => exact .nil _
  | @pair V i j M hi hj hne h ih =>
    rw [touched_cons] at hw
    refine .pair (hw (by simp)) (hw (by simp)) hne (ih ?_)
    intro x hx
    have he := touched_subset h hx
    exact mem_erase.mpr ⟨(mem_erase.mp he).1, mem_erase.mpr
      ⟨(mem_erase.mp (mem_erase.mp he).2).1, hw (by simp [hx])⟩⟩

theorem add_free (h : Crossing.Matching V M) {i j : L}
    (hi : i ∈ V) (hj : j ∈ V) (hn : i ≠ j)
    (hi' : i ∉ touched M) (hj' : j ∉ touched M) : Crossing.Matching V ((i,j) :: M) := by
  refine .pair hi hj hn (shrink h ?_)
  intro x hx
  exact mem_erase.mpr ⟨fun he => hj' (he ▸ hx),
    mem_erase.mpr ⟨fun he => hi' (he ▸ hx), touched_subset h hx⟩⟩

/-- Every eligible edge at the end touches an old or newly added edge. -/
def Maximal (V : Finset L) (E : L → L → Prop) (M : List (L × L)) :=
  ∀ i ∈ V, ∀ j ∈ V, E i j → i ∈ touched M ∨ j ∈ touched M

theorem greedy (h : Crossing.Matching V M) (E : L → L → Prop)
    (hne : ∀ i, ¬ E i i) :
    ∃ D, Crossing.Matching V (D ++ M) ∧ Crossing.Uses E D ∧ Maximal V E (D ++ M) := by
  generalize he : (V \ touched M).card = n
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases hm : Maximal V E M
    · exact ⟨[], h, by simp [Crossing.Uses], hm⟩
    unfold Maximal at hm
    push Not at hm
    obtain ⟨i, hi, j, hj, hij, hi', hj'⟩ := hm
    have hM := add_free h hi hj (fun e => hne i (e.symm ▸ hij)) hi' hj'
    have hss : V \ touched ((i,j) :: M) ⊂ V \ touched M := by
      rw [touched_cons]
      apply ssubset_def.mpr
      constructor
      · intro x hx
        obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨h₁, fun e => h₂ (by simp [e])⟩
      · intro hs
        have := hs (mem_sdiff.mpr ⟨hi, hi'⟩)
        simp at this
    obtain ⟨D, hd, hu, hc⟩ := ih _ ((card_lt_card hss).trans_eq he) hM rfl
    refine ⟨D ++ [(i,j)], by simpa [List.append_assoc] using hd, ?_,
      by simpa [List.append_assoc] using hc⟩
    intro k l hkl
    rcases List.mem_append.mp hkl with he | he
    · exact hu k l he
    · simp at he
      exact he.1.symm ▸ he.2.symm ▸ hij

/-- A matching has distinct slot pairs and no repeated endpoint. -/
theorem distinct (h : Crossing.Matching V M) : M.Nodup := by
  induction h with
  | nil => exact .nil
  | @pair V i j M hi hj hne h ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun he => (mem_erase.mp (mem_erase.mp (h.ends he).1).2).1 rfl, ih⟩

theorem separate (h : Crossing.Matching V M) (p q : L × L) (hp : p ∈ M) (hq : q ∈ M)
    (hne : p ≠ q) : Disjoint (ends p) (ends q) := by
  induction h with
  | nil => contradiction
  | @pair V i j M hi hj hij h ih =>
    have hx (x : L × L) (he : x ∈ M) : Disjoint (ends (i,j)) (ends x) := by
      apply disjoint_left.mpr
      intro k hk hke
      have hw : k ∈ (V.erase i).erase j :=
        touched_subset h (mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr he, hke⟩)
      simp only [ends, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp at hw
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · contradiction
    · exact hx _ hq
    · exact (hx _ hp).symm
    · exact ih hp hq

end
end SFM.FilterSweep
