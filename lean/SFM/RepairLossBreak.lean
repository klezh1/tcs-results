module

public import SFM.RepairLossCanon

/-!
# Splitting a list at the marked atoms

An unmarked stretch of a coarse row is already in decreasing key
order. Breaking at every mark gives at most twice the number of
marked atoms plus one such stretches and singleton marks in total.
Empty stretches are harmless.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
noncomputable section

variable {ι : Type} [DecidableEq ι] (χ : Finset ι)

private theorem marked_split_exists (l : List ι) :
    ∃ (v : List ι) (r : List (List ι)), v ++ r.flatten = l ∧ r.length = 2*touches χ l ∧
      (∀ i ∈ v, i ∉ χ) ∧ ∀ u ∈ r, (∀ i ∈ u, i ∉ χ) ∨ ∃ i, u = [i] := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp [touches],by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨v,r,hv,hr,hv',hr'⟩ := ih
    have h : touches χ (i :: l) = touches χ [i] + touches χ l := touches_append χ [i] l
    by_cases hi : i ∈ χ
    · refine ⟨[],[i]::v::r,by simp [hv],?_,by simp,?_⟩
      · have he : touches χ [i] = 1 := by simp [touches,hi]
        rw [List.length_cons,List.length_cons,hr,h,he]
        omega
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact Or.inr ⟨i,rfl⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact Or.inl hv'
      exact hr' _ hu
    · refine ⟨i::v,r,by simp [hv],?_,?_,hr'⟩
      · have he : touches χ [i] = 0 := by simp [touches,hi]
        rw [hr,h,he,zero_add]
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi
      exact hv' _ hj

theorem breaks_exists (l : List ι) :
    ∃ r : List (List ι), r.flatten = l ∧ r.length = 2*touches χ l + 1 ∧
      ∀ u ∈ r, (∀ i ∈ u, i ∉ χ) ∨ ∃ i, u = [i] := by
  obtain ⟨v,r,hv,hr,hv',hr'⟩ := marked_split_exists χ l
  refine ⟨v::r,hv,by rw [List.length_cons,hr],?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact Or.inl hv'
  exact hr' _ hu

def breaks (l : List ι) := (breaks_exists χ l).choose

theorem breaks_flatten (l : List ι) : (breaks χ l).flatten = l :=
  (breaks_exists χ l).choose_spec.1

theorem breaks_length (l : List ι) : (breaks χ l).length = 2*touches χ l + 1 :=
  (breaks_exists χ l).choose_spec.2.1

variable {α B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    (R : Scene α ι B Z)

theorem breaks_sorted (l : List ι)
    (hk : ∀ v : List ι, (∃ x y, l = x ++ v ++ y) → (∀ i ∈ v, i ∉ χ) →
      v.Pairwise (fun i j => R.key j ≤ R.key i)) :
    R.localSort (breaks χ l) = l := by
  have he : (breaks χ l).map R.sorted = breaks χ l := by
    refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
    intro u hu
    apply order_self (key := R.key) (ks := R.keys) keys_ordered (fun i _ => keys_mem (R.label i))
    rcases (breaks_exists χ l).choose_spec.2.2 u hu with h | ⟨i,rfl⟩
    · refine hk u ?_ h
      have ha := breaks_flatten χ l
      obtain ⟨x,y,hxy⟩ := List.mem_iff_append.mp hu
      rw [hxy,List.flatten_append,List.flatten_cons] at ha
      exact ⟨x.flatten,y.flatten,by rw [← ha,List.append_assoc]⟩
    simp
  rw [localSort,he,breaks_flatten]

end
end SFM.BaseField.Scene
