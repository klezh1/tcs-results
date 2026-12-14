module

public import JRP.RankFacts
public import JRP.Public
public import JRP.Positive

/-!
The public rank retains a full charge for each test touched on a
selected date. If the minimizing subset omits many jobs, those omissions
alone pay the bound. Otherwise every selected row has enough copies left
for each test containing it. The hidden rank remains positive and bounded
above by the original hidden fee.
-/

@[expose] public section
namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

/-- Each copy of the chosen row either remains active or is paid for
as a deletion in the rank formula. -/
private theorem active_after {q r t : ℕ} {z : Placement} {A : Finset Job} {X W : Finset ℕ}
    (hX : X ∈ atoms (calT q) q) (hw : X ⊆ W)
    (hc : q*r*((family q).card+1) ≤ (copiesAt q r z X t).card)
    (hd : (order q r z t \ A).card < q*r*(family q).card) :
    q*r ≤ (active W A).card := by
  have h : (copiesAt q r z X t).card ≤ (active W A ∪ (order q r z t \ A)).card := by
    apply card_le_card_of_injOn (fun k => (X, k))
    · intro k hk
      obtain ⟨hk, hzk⟩ := mem_filter.mp hk
      by_cases ha : (X, k) ∈ A
      · exact mem_union_left _ (mem_filter.mpr ⟨ha, hw⟩)
      · have hj : (X, k) ∈ order q r z t :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hX, hk⟩, hzk⟩
        exact mem_union_right _ (mem_sdiff.mpr ⟨hj, ha⟩)
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  have hsum := hc.trans (h.trans (card_union_le _ _))
  rw [Nat.mul_succ] at hsum
  omega

private theorem rank_daily_cost {q r : ℕ} {z : Placement} {F : Rule}
    (hF : ∀ X ∈ atoms (calT q) q, q*r*((family q).card+1) ≤ (copiesAt q r z X (F X)).card)
    (t : ℕ) :
    q*r * price q (batch (calT q) q F t) ≤ rankFee (reference q r) (order q r z t) := by
  let seen := (family q).filter (fun i => ∃ X ∈ batch (calT q) q F t, X ⊆ feature q i)
  change q*r * seen.card ≤ _
  obtain ⟨A, _, hA⟩ := rank_attain (reference q r) (order q r z t)
  rw [hA]
  rcases le_or_gt (q*r*(family q).card) (order q r z t \ A).card with hd | hd
  · have hs : seen.card ≤ (family q).card := card_le_card (filter_subset _ _)
    exact ((Nat.mul_le_mul_left _ hs).trans hd).trans (Nat.le_add_left _ _)
  · refine le_trans ?_ (Nat.le_add_right _ _)
    calc
      _ = ∑ _i ∈ seen, q*r := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ seen, pubPart q r (feature q i) A := by
        apply sum_le_sum
        intro i hi
        obtain ⟨_, X, hX, hw⟩ := mem_filter.mp hi
        obtain ⟨ha, he⟩ := mem_batch.mp hX
        have hc := hF X ha
        rw [he] at hc
        exact le_min le_rfl (active_after ha hw hc hd)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem rank_public_cost {q r : ℕ} {z : Placement} (hq : 2 ≤ q) (hr : 0 < r)
    (hz : eligible q r z) :
    q * ecost q r ≤ 5 * cost q r (rankFee (reference q r)) z := by
  let F : Rule := fun X =>
    if h : X ∈ atoms (calT q) q then Classical.choose (crowded_date hq hz h) else 0
  have hF : ∀ X ∈ atoms (calT q) q, q*r*((family q).card+1) ≤ (copiesAt q r z X (F X)).card := by
    intro X hX
    simp only [F, dite_eq_left hX]
    exact Classical.choose_spec (crowded_date hq hz hX)
  have hsel : IsSel q (calT q) F := by
    intro X hX hc
    have ha := mem_atoms.mpr ⟨hX, hc⟩
    have hpos : 0 < q*r*((family q).card+1) := by positivity
    obtain ⟨k, hk⟩ := card_pos.mp (hpos.trans_le (hF X ha))
    obtain ⟨hk, he⟩ := mem_filter.mp hk
    rw [← he]
    exact hz (X, k) (mem_product.mpr ⟨ha, hk⟩)
  have hlower : q*r * integral (calT q) q (price q) F ≤
      cost q r (rankFee (reference q r)) z := by
    unfold integral cost
    rw [mul_sum]
    exact sum_le_sum (fun t _ => rank_daily_cost hF t)
  calc
    q * ecost q r = q*r * (baseD q * q * (family q).card) := (mul_assoc _ _ _).symm
    _ ≤ q*r * (5 * integral (calT q) q (price q) F) :=
      Nat.mul_le_mul_left _ (forced_cost hq hsel)
    _ = 5 * (q*r * integral (calT q) q (price q) F) := mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left 5 hlower

theorem rank_secret_pos {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    {l : Placement} (hl : l ∈ labels (jobs q r))
    {z : Placement} (hz : eligible q r z) :
    0 < cost q r (rankFee (secret q r l)) z := by
  obtain ⟨j, hj, hp⟩ := secret_singleton hq hr hl
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨_, eligible_date hz hj, ?_⟩
  obtain ⟨A, _, hA⟩ := rank_attain (secret q r l) (order q r z (z j))
  rw [hA]
  by_cases ha : j ∈ A
  · have h := hp.trans_le ((secret_good q r l).2.1 _ _ (singleton_subset_iff.mpr ha))
    exact h.trans_le (Nat.le_add_right _ _)
  · refine lt_of_lt_of_le ?_ (Nat.le_add_left _ _)
    exact card_pos.mpr ⟨j, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj, rfl⟩, ha⟩⟩

theorem rank_secret_cost {q r : ℕ} (hq : 2 ≤ q) (l : Placement) :
    cost q r (rankFee (secret q r l)) l ≤ 12 * ecost q r :=
  le_trans (sum_le_sum fun _ _ => rank_le_fee _ _) (secret_cost hq l)

end
end JRP.Oracle
