module

public import JRP.Rank

/-!
The rank induced by an integer submodular fee. Every set contains a
subset of full rank on which all the cardinality constraints hold.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

theorem rank_attain (f : Fee) (S : Finset Job) :
    ∃ X ⊆ S, rankFee f S = f X + (S \ X).card := by
  obtain ⟨X, hx, he⟩ := exists_mem_eq_inf' (powerset_nonempty S)
    (fun X => f X + (S \ X).card)
  exact ⟨X, mem_powerset.mp hx, he⟩

theorem rank_le {X S : Finset Job} (f : Fee) (h : X ⊆ S) :
    rankFee f S ≤ f X + (S \ X).card :=
  inf'_le (fun Y => f Y + (S \ Y).card) (mem_powerset.mpr h)

theorem rank_le_fee (f : Fee) (S : Finset Job) : rankFee f S ≤ f S := by
  simpa using rank_le f (Subset.refl S)

/-- Intersect a minimizer with the smaller set to compare ranks.
Unions and intersections of two minimizers witness submodularity. -/
theorem rank_ok {f : Fee} (hf : good f) : rankAxioms (rankFee f) := by
  have hcard (S : Finset Job) : rankFee f S ≤ S.card := by
    simpa [hf.1] using rank_le f (empty_subset S)
  refine ⟨⟨Nat.eq_zero_of_le_zero (hcard ∅), ?_, ?_⟩, hcard⟩
  · intro A B hab
    obtain ⟨Y, _, hy⟩ := rank_attain f B
    rw [hy]
    refine (rank_le (X := A ∩ Y) f inter_subset_left).trans ?_
    rw [sdiff_inter_self_left]
    exact Nat.add_le_add (hf.2.1 _ _ inter_subset_right)
      (card_le_card (sdiff_subset_sdiff hab (Subset.refl Y)))
  · intro A B
    obtain ⟨X, hx, he⟩ := rank_attain f A
    obtain ⟨Y, hy, he'⟩ := rank_attain f B
    have hu := union_subset_union hx hy
    have hi := inter_subset_inter hx hy
    refine (Nat.add_le_add (rank_le f hu) (rank_le f hi)).trans ?_
    have hs := hf.2.2 X Y
    have hab := card_union_add_card_inter A B
    have hxy := card_union_add_card_inter X Y
    have ca := card_sdiff_add_card_eq_card hx
    have cb := card_sdiff_add_card_eq_card hy
    have cu := card_sdiff_add_card_eq_card hu
    have ci := card_sdiff_add_card_eq_card hi
    omega

theorem card_le_rank {f : Fee} (hf : good f) {I S : Finset Job}
    (hI : I ⊆ S) (h : ∀ X ⊆ I, X.card ≤ f X) : I.card ≤ rankFee f S := by
  refine le_trans ?_ ((rank_ok hf).1.2.1 I S hI)
  obtain ⟨X, hx, he⟩ := rank_attain f I
  rw [he, Nat.add_comm, ← card_sdiff_add_card_eq_card hx]
  exact Nat.add_le_add_left (h X hx) _

/-- Retain a new element precisely when it raises the rank. Submodularity
then forces the same increase on the smaller retained subset. -/
private theorem full_rank_subset {f : Fee} (hf : good f) (S : Finset Job) :
    ∃ I ⊆ S, I.card = rankFee f S ∧ rankFee f I = I.card := by
  have hr := rank_ok hf
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, hr.1.1.symm, hr.1.1⟩
  | insert a S ha ih =>
    obtain ⟨I, hi, hsize, he⟩ := ih
    have hmono := hr.1.2.1 S _ (subset_insert a S)
    rcases hmono.eq_or_lt with h | h
    · exact ⟨I, hi.trans (subset_insert a S), hsize.trans h, he⟩
    · have hsub := hr.1.2.2 (insert a I) S
      rw [insert_union, union_eq_right.mpr hi, insert_inter_of_notMem ha,
        inter_eq_left.mpr hi] at hsub
      have hcard := card_insert_of_notMem (show a ∉ I from fun h => ha (hi h))
      have hbound := hr.2 (insert a I)
      exact ⟨insert a I, insert_subset_insert a hi, by omega, by omega⟩

theorem rank_basis {f : Fee} (hf : good f) (S : Finset Job) :
    ∃ I ⊆ S, I.card = rankFee f S ∧ ∀ X ⊆ I, X.card ≤ f X := by
  obtain ⟨I, hi, hsize, he⟩ := full_rank_subset hf S
  refine ⟨I, hi, hsize, ?_⟩
  intro X hx
  have hle := rank_le f hx
  have hc := card_sdiff_add_card_eq_card hx
  omega

end
end JRP.Oracle
