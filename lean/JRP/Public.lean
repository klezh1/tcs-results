module

public import JRP.OracleDefs

/-!
# Public cost of an arbitrary placement

For each original request, select a date serving at least the average
number of its copies. Every feature touched by the selected request
reaches its public cap on that date.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

def copiesAt (q r : ℕ) (z : Placement) (X : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (range (copies q r)).filter (fun k => z (X, k) = t)

theorem crowded_date {q r : ℕ} {z : Placement} {X : Finset ℕ}
    (hq : 2 ≤ q) (hz : eligible q r z) (hX : X ∈ atoms (calT q) q) :
    ∃ t, q*r*((family q).card+1) ≤ (copiesAt q r z X t).card := by
  have hd := (mem_atoms.mp hX).1
  have hmap : Set.MapsTo (fun k => z (X, k)) (range (copies q r)) (Icc 1 (calT q)) := by
    intro k hk
    obtain ⟨⟨x, hx, hxz⟩, y, hy, hzy⟩ := hz (X, k) (mem_product.mpr ⟨hX, hk⟩)
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hd hx)).1.trans hxz, hzy.trans (mem_Icc.mp (hd hy)).2⟩
  have hT := calT_lower hq
  have hne : (Icc 1 (calT q)).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  by_contra! h
  have hsum := sum_lt_sum_of_nonempty hne (fun t _ => h t)
  unfold copiesAt at hsum
  rw [← card_eq_sum_card_fiberwise hmap, card_range, sum_const, Nat.nsmul_eq_mul,
      Nat.card_Icc, Nat.add_sub_cancel] at hsum
  exact (Nat.lt_irrefl _) hsum

/-- A participating feature sees all the copies served on the chosen date. -/
private theorem daily_cost {q r : ℕ} {z : Placement} {F : Rule}
    (hF : ∀ X ∈ atoms (calT q) q, q*r ≤ (copiesAt q r z X (F X)).card) (t : ℕ) :
    q*r * price q (batch (calT q) q F t) ≤ reference q r (order q r z t) := by
  let seen := (family q).filter (fun i => ∃ X ∈ batch (calT q) q F t, X ⊆ feature q i)
  change q*r * seen.card ≤ _
  calc
    _ = ∑ _i ∈ seen, q*r := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ seen, pubPart q r (feature q i) (order q r z t) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨_, X, hX, hW⟩ := mem_filter.mp hi
      obtain ⟨ha, he⟩ := mem_batch.mp hX
      refine le_min le_rfl ((hF X ha).trans ?_)
      apply card_le_card_of_injOn (fun k => (X, k))
      · intro k hk
        obtain ⟨hk, hzk⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨ha, hk⟩, hzk.trans he⟩, hW⟩
      · exact fun _ _ _ _ h => congrArg Prod.snd h
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem public_cost {q r : ℕ} {z : Placement} (hq : 2 ≤ q) (hr : 0 < r)
    (hz : eligible q r z) :
    q * ecost q r ≤ 5 * cost q r (reference q r) z := by
  let F : Rule := fun X =>
    if h : X ∈ atoms (calT q) q then Classical.choose (crowded_date hq hz h) else 0
  have hF : ∀ X ∈ atoms (calT q) q, q*r ≤ (copiesAt q r z X (F X)).card := by
    intro X hX
    simp only [F, dite_eq_left hX]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Classical.choose_spec (crowded_date hq hz hX))
  have hsel : IsSel q (calT q) F := by
    intro X hX hc
    have ha := mem_atoms.mpr ⟨hX, hc⟩
    have hpos : 0 < q*r := by positivity
    obtain ⟨k, hk⟩ := card_pos.mp (hpos.trans_le (hF X ha))
    obtain ⟨hk, he⟩ := mem_filter.mp hk
    rw [← he]
    exact hz (X, k) (mem_product.mpr ⟨ha, hk⟩)
  have hlower : q*r * integral (calT q) q (price q) F ≤ cost q r (reference q r) z := by
    unfold integral cost
    rw [mul_sum]
    exact sum_le_sum (fun t _ => daily_cost hF t)
  calc
    q * ecost q r = q*r * (baseD q * q * (family q).card) := (mul_assoc _ _ _).symm
    _ ≤ q*r * (5 * integral (calT q) q (price q) F) :=
      Nat.mul_le_mul_left _ (forced_cost hq hsel)
    _ = 5 * (q*r * integral (calT q) q (price q) F) := mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left 5 hlower

end
end JRP.Oracle
