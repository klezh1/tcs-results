module

public import SFM.BaseFieldExteriorStable
public import SFM.InternalPriceSortBuild

/-!
# Matching canonical sorting trees

The two trees split at the same occupied angular positions. They
share the entire comparison word on each untouched subtree.
-/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Slots BaseField.Scene Repair Interleave
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z]
    {n N l : ℕ} {a b u h C : ℝ} {K K' : Canon s Y Z n N l a b u h C}
    {L M : List (Fin l)} [Nonempty Z]

theorem Exterior.sort (d : ℕ) {r : List (List (Fin l))} {P : Finset (Fin l)}
    (e : K.Exterior K' r.flatten) (hs : K.scene.Segment P r.flatten)
    (ho : K.scene.Ordered r.flatten) (hs' : K'.scene.Segment P r.flatten)
    (ho' : K'.scene.Ordered r.flatten) :
    sortAt K.witness P d r = sortAt K'.witness P d r := by
  induction d generalizing r P with
  | zero =>
    cases r with
    | nil => rfl
    | cons v r =>
      rw [List.flatten_cons] at e hs ho hs' ho'
      exact (e.sublist (List.sublist_append_left _ _)).tie
        hs.split.1 ho.split.1 hs'.split.1 ho'.split.1
  | succ d ih =>
    by_cases he : r = []
    · subst r
      simp [sortAt]
    let u := r.take (2^d)
    let v := r.drop (2^d)
    have hr : u ++ v = r := List.take_append_drop _ _
    rw [← hr,List.flatten_append] at e hs ho hs' ho'
    have hl := ih (r := u) (e.sublist (List.sublist_append_left _ _))
      hs.split.1 ho.split.1 hs'.split.1 ho'.split.1
    have hm := ih (r := v) (e.sublist (List.sublist_append_right _ _))
      hs.split.2.1 ho.split.2.1 hs'.split.2.1 ho'.split.2.1
    rw [sortAt,sortAt,ite_eq_right he,ite_eq_right he]
    exact congrArg₂ List.append (congrArg₂ List.append hl hm) (e.merge P)

variable [Nonempty Y] (K)

def chunks := (Runs.chunks (K.q ∘ id) K.order).choose

omit [Fintype Y] [Fintype Z] [Nonempty Z] [Nonempty Y] in
theorem chunks_eq (hq : K.q = K'.q) : K.chunks = K'.chunks := by
  unfold chunks
  simp only [hq]

omit [Fintype Y] [Fintype Z] [Nonempty Z] [Nonempty Y] in
theorem chunks_flatten : K.chunks.flatten = List.finRange l :=
  (Runs.chunks (K.q ∘ id) K.order).choose_spec.1

omit [Nonempty Z] [Nonempty Y] in
theorem chunks_length : K.chunks.length = K.scene.positions (List.finRange l) :=
  (Runs.chunks (K.q ∘ id) K.order).choose_spec.2.1

omit [Fintype Y] [Fintype Z] [Nonempty Z] [Nonempty Y] in
theorem chunks_constant : ∀ v ∈ K.chunks, Runs.constant K.q v :=
  (Runs.chunks (K.q ∘ id) K.order).choose_spec.2.2

theorem sorting : K.design.sorting =
    sortAt K.witness ∅ (Nat.clog 2 (K.scene.positions (List.finRange l))) K.chunks :=
  fixedSort K.witness K.stock K.segment K.order

theorem terminal : K.design.collection.length + K.design.crossing.length ≤
    2*K.scene.keys.length + K.scene.keys.length^2 :=
  fixedTerminal K.witness K.stock K.segment K.order

variable {K}

theorem Exterior.sorting_eq (e : K.Exterior K' (List.finRange l)) (hq : K.q = K'.q) :
    K.design.sorting = K'.design.sorting := by
  rw [K.sorting,K'.sorting,← K.chunks_length,← K'.chunks_length,K.chunks_eq hq]
  apply Exterior.sort
  · rwa [K'.chunks_flatten]
  · rw [K'.chunks_flatten]; exact K.segment
  · rw [K'.chunks_flatten]; exact K.order
  · rw [K'.chunks_flatten]; exact K'.segment
  · rw [K'.chunks_flatten]; exact K'.order

end
end SFM.Sparse.Canon
