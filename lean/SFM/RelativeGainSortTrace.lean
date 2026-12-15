module

public import SFM.BaseFieldExterior

/-!
# One marker per threshold in an ordered row

Take the last position satisfying each prefix predicate. A comparison
interval missing every marker has constant membership in every prefix.
This also works when many consecutive positions have the same value.
-/

@[expose] public section
namespace SFM.RelativeGain.Trace
open Finset
open scoped Classical
noncomputable section

variable {l : ℕ}

def boundary (p : Fin l → Prop) : Finset (Fin l) :=
  if h : (univ.filter p).Nonempty then {(univ.filter p).max' h} else ∅

def markers (c : Finset (Fin l → Prop)) := c.biUnion boundary

theorem small (c : Finset (Fin l → Prop)) : (markers c).card ≤ c.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ c, 1 := by
      apply sum_le_sum
      intro p _
      unfold boundary
      split <;> simp
    _ = _ := by simp

private theorem order (l : ℕ) : (List.finRange l).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

theorem constant_on {q : Fin l → ℝ}
    (hq : (List.finRange l).Pairwise (fun i j => q j ≤ q i))
    {c : Finset (Fin l → Prop)}
    (hc : ∀ p ∈ c, ∀ i j, q j ≤ q i → p j → p i)
    {L : List (Fin l)} (hL : ∃ x y, List.finRange l = x ++ L ++ y)
    (hz : ∀ i ∈ L, i ∉ markers c)
    (p : Fin l → Prop) (hp : p ∈ c) (i : Fin l) (hi : i ∈ L)
    (j : Fin l) (hj : j ∈ L) : p i ↔ p j := by
  suffices ∀ u ∈ L, ∀ v ∈ L, p u → p v from ⟨this i hi j hj, this j hj i hi⟩
  intro u hu v hv pu
  have pu' : u ∈ univ.filter p := mem_filter.mpr ⟨mem_univ _,pu⟩
  have hne : (univ.filter p).Nonempty := ⟨u,pu'⟩
  let t := (univ.filter p).max' hne
  have pt : p t := (mem_filter.mp (max'_mem _ hne)).2
  obtain ⟨x,y,hxy⟩ := hL
  have ht := List.mem_finRange t
  rw [hxy,List.mem_append,List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · have ho := order l
    rw [hxy] at ho
    have htu := (List.pairwise_append.mp (List.pairwise_append.mp ho).1).2.2 t ht u hu
    exact False.elim ((not_lt_of_ge (le_max' _ _ pu')) htu)
  · apply False.elim
    apply hz t ht
    apply mem_biUnion.mpr
    refine ⟨p,hp,?_⟩
    rw [boundary,dite_eq_left hne]
    exact mem_singleton_self _
  · rw [hxy] at hq
    exact hc p hp v t ((List.pairwise_append.mp hq).2.2 v
      (List.mem_append_right x hv) t ht) pt

end
end SFM.RelativeGain.Trace
