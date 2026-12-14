module

public import JRP.RankFacts
public import JRP.Private
import Mathlib.Combinatorics.Hall.Finite

/-!
Assigning an independent set of copies to public features. Each feature
has `q*r` slots. The public capacity inequalities on all subsets imply
Hall's condition for these slots.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

private def slots (q r : ℕ) (j : Job) : Finset (Index × ℕ) :=
  ((family q).filter (fun v => j.1 ⊆ feature q v)) ×ˢ range (q*r)

/-- Every feature touched by a set of copies makes all of its slots
available to that set. Its public contribution is at most this many. -/
private theorem slot_bound {q r : ℕ} {I : Finset Job} (X : Finset I) :
    reference q r (X.image Subtype.val) ≤
      (X.biUnion (fun j => slots q r j.val)).card := by
  let Y := X.image Subtype.val
  let seen := fun v => (active (feature q v) Y).Nonempty
  calc
    _ ≤ ∑ v ∈ family q, if seen v then q*r else 0 := by
      unfold reference
      apply sum_le_sum
      intro v _
      split
      · exact min_le_left _ _
      · rename_i hv
        have hz : (active (feature q v) Y).card = 0 :=
          Nat.eq_zero_of_not_pos (fun hp => hv (card_pos.mp hp))
        exact (min_le_right _ _).trans_eq hz
    _ = ((family q).filter seen ×ˢ range (q*r)).card := by
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, card_product, card_range]
    _ ≤ _ := by
      apply card_le_card
      intro p hp
      obtain ⟨hv, ht⟩ := mem_product.mp hp
      obtain ⟨hv, j, hj⟩ := mem_filter.mp hv
      obtain ⟨hjy, hsub⟩ := mem_filter.mp hj
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hjy
      exact mem_biUnion.mpr ⟨u, hu, mem_product.mpr ⟨mem_filter.mpr ⟨hv, hsub⟩, ht⟩⟩

/-- Match the elements of the finite subtype and extend the assignment
arbitrarily outside it. Only the matching on `I` will be used. -/
private theorem match_slots {q r : ℕ} {I : Finset Job}
    (hi : ∀ X ⊆ I, X.card ≤ reference q r X) :
    ∃ a : Job → Index × ℕ, Set.InjOn a I ∧ ∀ j ∈ I, a j ∈ slots q r j := by
  let choices := fun j : I => slots q r j.val
  have hall (X : Finset I) : X.card ≤ (X.biUnion choices).card := by
    have hx : X.image Subtype.val ⊆ I := by
      intro j hj
      obtain ⟨u, _, rfl⟩ := mem_image.mp hj
      exact u.property
    calc
      X.card = (X.image Subtype.val).card := (card_image_of_injective X Subtype.val_injective).symm
      _ ≤ reference q r (X.image Subtype.val) := hi _ hx
      _ ≤ _ := slot_bound X
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  let a := fun j : Job => if hj : j ∈ I then f ⟨j, hj⟩ else default
  have ha (j : Job) (hj : j ∈ I) : a j = f ⟨j, hj⟩ := dite_eq_left hj
  refine ⟨a, ?_, ?_⟩
  · intro j hj k hk he
    rw [ha j hj, ha k hk] at he
    exact congrArg Subtype.val (hf he)
  · intro j hj
    rw [ha j hj]
    exact hmem ⟨j, hj⟩

/-- Fix a basis and assign each copy to a feature containing its tickets.
The assignment uses at most `q*r` copies of any feature. -/
theorem assigned_basis {q r : ℕ} (S : Finset Job) :
    ∃ (I : Finset Job) (a : Job → Index), I ⊆ S ∧ I.card = rankFee (reference q r) S ∧
      (∀ j ∈ I, a j ∈ family q ∧ j.1 ⊆ feature q (a j)) ∧
      (∀ v ∈ family q, (I.filter (fun j => a j = v)).card ≤ q*r) := by
  obtain ⟨I, hi, hcard, hind⟩ := rank_basis (reference_good q r) S
  obtain ⟨a, hinj, hslots⟩ := match_slots hind
  refine ⟨I, fun j => (a j).1, hi, hcard, ?_, ?_⟩
  · intro j hj
    exact mem_filter.mp (mem_product.mp (hslots j hj)).1
  · intro v _
    refine (card_le_card_of_injOn (t := range (q*r)) (fun j => (a j).2) ?_ ?_).trans_eq
      (card_range _)
    · intro j hj
      exact (mem_product.mp (hslots j (mem_filter.mp hj).1)).2
    · intro j hj k hk he
      obtain ⟨hj, hjv⟩ := mem_filter.mp hj
      obtain ⟨hk, hkv⟩ := mem_filter.mp hk
      exact hinj hj hk (Prod.ext (hjv.trans hkv.symm) he)

end
end JRP.Oracle
