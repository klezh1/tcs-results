module

public import JRP.Tail

/-!
Agreement of the two oracle values on a fixed query. For each feature we
choose enough active copies to attain the public cap before looking at any
labels. Disagreement requires an overloaded bucket among these copies.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

/-- Count an exceptional labeling once for each witness it has. -/
theorem union_bound {ι : Type} (I : Finset ι) (E : Placement → ι → Prop)
    {L : Finset Placement} {P : Placement → Prop} {K C : ℕ}
    (hw : ∀ l ∈ L, P l → ∃ i ∈ I, E l i)
    (he : ∀ i ∈ I, K * (∑ l ∈ L, ind (E l i)) ≤ C) :
    K * (∑ l ∈ L, ind (P l)) ≤ I.card * C := by
  calc
    _ ≤ K * ∑ l ∈ L, ∑ i ∈ I, ind (E l i) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro l hl
      by_cases hp : P l
      · obtain ⟨i, hi, hli⟩ := hw l hl hp
        refine le_trans ?_ (single_le_sum (f := fun i => ind (E l i))
          (fun _ _ => Nat.zero_le _) hi)
        simp [ind, hp, hli]
      · simp [ind, hp]
    _ = ∑ i ∈ I, K * ∑ l ∈ L, ind (E l i) := by rw [sum_comm, mul_sum]
    _ ≤ ∑ _i ∈ I, C := sum_le_sum he
    _ = I.card * C := by rw [sum_const, Nat.nsmul_eq_mul]

/-- The chosen copies attain the full public value if all their buckets fit.
Conversely the hidden contribution cannot exceed the number of active copies. -/
private theorem part_eq {q r : ℕ} {W : Finset ℕ} {S U : Finset Job} {l : Placement}
    (hs : S ⊆ jobs q r) (hu : U ⊆ active W S) (hc : U.card = pubPart q r W S)
    (hl : l ∈ labels (jobs q r)) (hfit : ∀ t ∈ W, (bucket U l t).card ≤ 4*r) :
    pubPart q r W S = hidPart q r l W S := by
  have hmap : ∀ j ∈ active W S, l j ∈ W := by
    intro j hj
    obtain ⟨hjs, hjw⟩ := mem_filter.mp hj
    exact hjw ((mem_labels.mp hl).1 j (hs hjs))
  have hsum (A : Finset Job) (ha : A ⊆ active W S) :
      A.card = ∑ t ∈ W, (bucket A l t).card :=
    card_eq_sum_card_fiberwise (f := l) (fun j hj => hmap j (ha hj))
  unfold hidPart
  apply le_antisymm
  · refine le_min (min_le_left _ _) ?_
    rw [← hc, hsum U hu]
    apply sum_le_sum
    intro t ht
    exact le_min (hfit t ht) (card_le_card (filter_subset_filter _ hu))
  · unfold pubPart
    refine le_min (min_le_left _ _) ?_
    rw [hsum _ (Subset.refl _)]
    exact (min_le_right _ _).trans (sum_le_sum fun _ _ => min_le_right _ _)

/-- For one feature the possible witnesses are its ticket dates. -/
private theorem part_bound {q r : ℕ} (hq : 2 ≤ q) {S : Finset Job}
    (hs : S ⊆ jobs q r) (W : Finset ℕ) :
    2^r * (∑ l ∈ labels (jobs q r), ind (pubPart q r W S ≠ hidPart q r l W S)) ≤
      W.card * (labels (jobs q r)).card := by
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq (s := active W S) (n := pubPart q r W S)
    (min_le_right _ _)
  have huj : U ⊆ jobs q r := hu.trans ((filter_subset _ _).trans hs)
  have hun : U.card ≤ q*r := hc.trans_le (min_le_left _ _)
  refine union_bound W (fun l t => 4*r < (bucket U l t).card) ?_ ?_
  · intro l hl hne
    by_contra h
    exact hne (part_eq hs hu hc hl (fun t ht => le_of_not_gt (fun hlt => h ⟨t, ht, hlt⟩)))
  · exact fun t _ => label_tail hq huj hun t

/-- A fixed query disagrees on at most the indicated fraction of labelings. -/
theorem query_bound {q r : ℕ} (hq : 2 ≤ q) {S : Finset Job} (hs : S ⊆ jobs q r) :
    2^r * countBad (labels (jobs q r)) (reference q r) (secret q r) S ≤
      ((family q).card * calT q) * (labels (jobs q r)).card := by
  unfold countBad
  rw [mul_assoc]
  refine union_bound (family q)
    (fun l i => pubPart q r (feature q i) S ≠ hidPart q r l (feature q i) S) ?_ ?_
  · intro l _ hne
    by_contra h
    apply hne
    unfold reference secret
    exact sum_congr rfl fun i hi => not_ne_iff.mp (fun hne' => h ⟨i, hi, hne'⟩)
  · intro i hi
    have hsize : (feature q i).card ≤ calT q := by
      refine (card_le_card (feature_mem hq hi)).trans_eq ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (part_bound hq hs _).trans (Nat.mul_le_mul_right _ hsize)

end
end JRP.Oracle
