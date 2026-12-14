module

public import JRP.Laws

/-!
Counting later cells at the common endpoint. Fixing the gap table `v`
makes every exponent use the same gap across the entire fibre of `u j`.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

/-- Each output covers a set of coordinates in an interval of length at most `w`.
Summing those sizes bounds the number of coordinates covered by any output. -/
private theorem count_cells {T L : Finset ℕ} {w : ℕ} (C : ℕ → ℕ → Prop)
    (h : ∀ z ∈ L, ∀ a ∈ T, ∀ b ∈ T, C a z → C b z → b < a + w) :
    (∑ t ∈ T, ind (∃ z ∈ L, C t z)) ≤ w * L.card := by
  calc
    _ ≤ ∑ t ∈ T, ∑ z ∈ L, ind (C t z) := by
      refine sum_le_sum fun t _ => ?_
      by_cases ht : ∃ z ∈ L, C t z
      · rw [ind, ite_eq_left ht]
        obtain ⟨z, hz, hc⟩ := ht
        have hone : ind (C t z) = 1 := ite_eq_left hc
        exact hone.ge.trans (single_le_sum (f := fun x => ind (C t x))
          (fun _ _ => Nat.zero_le _) hz)
      · rw [ind, ite_eq_right ht]
        exact Nat.zero_le _
    _ = ∑ z ∈ L, ∑ t ∈ T, ind (C t z) := sum_comm
    _ ≤ ∑ _z ∈ L, w := by
      refine sum_le_sum fun z hz => ?_
      unfold ind
      rw [← card_filter]
      let S := T.filter (fun t => C t z)
      change S.card ≤ w
      by_cases hs : S.Nonempty
      · let a := S.min' hs
        have ha : a ∈ S := S.min'_mem hs
        have hsub : S ⊆ Ico a (a + w) := by
          intro b hb
          obtain ⟨haT, hca⟩ := mem_filter.mp ha
          obtain ⟨hbT, hcb⟩ := mem_filter.mp hb
          exact mem_Ico.mpr ⟨S.min'_le b hb, h z hz a haT b hbT hca hcb⟩
        simpa using card_le_card hsub
      · simp [not_nonempty_iff_eq_empty.mp hs]
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- The decrement at `j` first affects the mark at `j + 1`. -/
private theorem inc_update {m B q D j r t : ℕ} {F : Rule} {u v : Seq} :
    inc q D F (marks m B (Function.update u j t) v) j r =
      inc q D F (marks m B u v) j r := by
  have hp : ∀ n ≤ j + 1, pref (marks m B (Function.update u j t) v) n =
      pref (marks m B u v) n := by
    intro n hn
    apply image_congr
    intro i hi
    have hin := mem_range.mp hi
    unfold marks expo
    have he : (∑ k ∈ range i, (Function.update u j t k + 1)) =
        ∑ k ∈ range i, (u k + 1) := by
      refine sum_congr rfl fun k hk => ?_
      have hki := mem_range.mp hk
      rw [Function.update_of_ne (show k ≠ j by omega)]
    rw [he]
  unfold inc scores
  rw [hp _ le_rfl, hp j (Nat.le_succ _)]

/-- If two choices differ by at least the entire width of the later
decrement, the right endpoint of the first cell precedes or equals the
left endpoint of the second. -/
private theorem separated_cells {m B j k a b : ℕ} {u v : Seq}
    (hB : 2 ≤ B) (hv : v ∈ vs m B) (hu : u ∈ us m) (hj : j < k) (hk : k < m)
    (hab : a + widths m k ≤ b) :
    marks m B (Function.update u j a) v (k+1) ≤
      marks m B (Function.update u j b) v k := by
  have hs (t : ℕ) : (∑ i ∈ range k, (Function.update u j t i + 1)) =
      (∑ i ∈ (range k).erase j, (u i + 1)) + (t + 1) := by
    rw [← sum_erase_add _ _ (mem_range.mpr hj), Function.update_self]
    apply congrArg (· + (t + 1))
    refine sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  have he : expo m (Function.update u j b) k ≤
      expo m (Function.update u j a) (k+1) := by
    have huk := (mem_box.mp hu).1 k hk
    unfold expo
    rw [sum_range_succ, hs, hs, Function.update_of_ne hj.ne']
    omega
  unfold marks
  apply Nat.sub_le_sub_left
  rcases he.eq_or_lt with h | h
  · rw [h]
  · exact (gap_strict hB hv h (expo_lt _).le).le

/-- At the common probe, a later cell meets a fixed increment on at most
a `2^(-(l-j-1))` fraction of the draws per output in the increment. -/
theorem cell_bound {m B q j l : ℕ} {F : Rule} {v : Seq}
    (hB : 2 ≤ B) (hv : v ∈ vs m B) (hj : j < l) (hl : l + 1 < m) :
    2^(l-j-1) * (∑ u ∈ us m,
       ind (hit q (dom m B) F (marks m B u v) j l (terminal m B v))) ≤
    ∑ u ∈ us m, (inc q (dom m B) F (marks m B u v) j (terminal m B v)).card := by
  obtain _ | k := l
  · omega
  have hw : widths m j = widths m k * 2^(k+1-j-1) := by
    unfold widths
    rw [← pow_add, show m - (k + 1) + (k + 1 - j - 1) = m - (j + 1) by omega]
  have hpos : 0 < widths m k := by unfold widths; positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← Nat.mul_assoc, ← hw]
  unfold us
  rw [fibre_count (show j < m by omega), Finset.mul_sum]
  refine sum_le_sum fun u hu => ?_
  simp only [hit, inc_update, Nat.add_sub_cancel]
  let y (t : ℕ) := marks m B (Function.update u j t) v
  apply count_cells (fun t z => y t k < z ∧ z ≤ y t (k+1))
  intro z _ a _ b hb haZ hbZ
  by_contra! hab
  have hjk : j < k := by
    have hb' := mem_range.mp hb
    by_contra! h
    have : j = k := by omega
    rw [this] at hb'
    omega
  have hsep := separated_cells hB hv hu hjk (by omega) hab
  exact hbZ.1.not_ge (haZ.2.trans hsep)

end
end JRP
