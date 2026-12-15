module

public import SFM.InternalPriceCanonPatch

/-! # Already ordered blocks have no comparison instructions -/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Slots BaseField.Scene Repair Interleave InternalPrice
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z]
    {n N l : ℕ} {a b u h C : ℝ} (K : Canon s Y Z n N l a b u h C)
    {K' : Canon s Y Z n N l a b u h C} (χ : Finset (Fin l)) [Nonempty Z] [Nonempty Y]

omit [Nonempty Y] in
theorem sortAt_idle (d : ℕ) (r : List (List (Fin l))) {P : Finset (Fin l)}
    (hs : K.scene.Segment P r.flatten) (ho : K.scene.Ordered r.flatten)
    (hk : r.flatten.Pairwise fun i j => K.scene.key j ≤ K.scene.key i) :
    sortAt K.witness P d r = [] := by
  induction d generalizing r P with
  | zero =>
    cases r with
    | nil => rfl
    | cons u r =>
      rw [List.flatten_cons] at hs ho hk
      exact tieAt_idle K.witness hs.split.1 ho.split.1
        (ordered_self (List.pairwise_append.mp hk).1)
  | succ d ih =>
    by_cases hn : r = []
    · simp [sortAt,hn]
    let L := r.take (2^d)
    let M := r.drop (2^d)
    have hr : r.flatten = L.flatten ++ M.flatten := by
      rw [← List.flatten_append,List.take_append_drop]
    rw [hr] at hs ho hk
    obtain ⟨hl,hm,_⟩ := List.pairwise_append.mp hk
    have h₁ := ih L hs.split.1 ho.split.1 hl
    have h₂ := ih M hs.split.2.1 ho.split.2.1 hm
    have h₃ : K.scene.mergeAt P L.flatten M.flatten = [] := by
      apply mergeAt_idle
      rw [ordered_self hl,ordered_self hm,ordered_self hk]
    rw [sortAt,ite_eq_right hn]
    exact (congrArg₂ List.append (congrArg₂ List.append h₁ h₂) h₃).trans rfl

omit [Nonempty Y] in
theorem coarse_sort
    (he : ∀ L : List (Fin l), (∃ x y, List.finRange l = x ++ L ++ y) →
      (∀ i ∈ L, i ∉ χ) → L.Pairwise (fun i j => K.scene.key j ≤ K.scene.key i))
    (d : ℕ) (r : List (List (Fin l))) {P : Finset (Fin l)}
    (hs : K.scene.Segment P r.flatten) (ho : K.scene.Ordered r.flatten)
    (ha : ∃ x y, List.finRange l = x ++ r.flatten ++ y) :
    sortAt K.witness P d r = patchAt K.witness χ P d r := by
  induction d generalizing r P with
  | zero =>
    rw [patchAt]
    split
    · exact K.sortAt_idle _ _ hs ho (he _ ha (touches_none χ ‹_›))
    · rfl
  | succ d ih =>
    by_cases hz : touches χ r.flatten = 0
    · rw [patchAt,ite_eq_left hz]
      exact K.sortAt_idle _ _ hs ho (he _ ha (touches_none χ hz))
    have hn : r ≠ [] := by rintro rfl; exact hz rfl
    let L := r.take (2^d)
    let M := r.drop (2^d)
    have hr : r.flatten = L.flatten ++ M.flatten := by
      rw [← List.flatten_append,List.take_append_drop]
    rw [hr] at hs ho ha
    obtain ⟨x,y,hy⟩ := ha
    have hl := ih L hs.split.1 ho.split.1
      ⟨x, M.flatten ++ y, by rw [hy]; simp [List.append_assoc]⟩
    have hm := ih M hs.split.2.1 ho.split.2.1
      ⟨x ++ L.flatten, y, by rw [hy]; simp [List.append_assoc]⟩
    rw [patchAt,ite_eq_right hz,sortAt,ite_eq_right hn]
    exact congrArg₂ List.append (congrArg₂ List.append hl hm) rfl

theorem coarse_eq
    (he : ∀ L : List (Fin l), (∃ x y, List.finRange l = x ++ L ++ y) →
      (∀ i ∈ L, i ∉ χ) → L.Pairwise (fun i j => K.scene.key j ≤ K.scene.key i)) :
    K.design.acts = K.patch χ := by
  rw [patch,Design.acts,Design.initial,K.sorting,← K.chunks_length]
  rw [K.coarse_sort χ he _ _ (by rw [K.chunks_flatten]; exact K.segment)
    (by rw [K.chunks_flatten]; exact K.order) ⟨[],[],by simp [K.chunks_flatten]⟩]

end
end SFM.Sparse.Canon
