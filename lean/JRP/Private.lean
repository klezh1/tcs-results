module

public import JRP.OracleDefs

/-!
Both oracle fees are sums of capped counts. For the hidden fee, placing
each copy on its label date means that each label contributes to just one
order. Its contribution in any one feature is at most `4*r`.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

private theorem good_count (p : Job → Prop) [DecidablePred p] :
    good (fun S => (S.filter p).card) := by
  refine ⟨by simp, fun _ _ h => card_le_card (filter_subset_filter p h), ?_⟩
  intro A B
  dsimp only
  rw [filter_union, filter_inter_distrib, card_union_add_card_inter]

/-- A cap preserves submodularity because the intersection costs no more
than either original set. -/
private theorem good_cap (k : ℕ) {f : Fee} (hf : good f) :
    good (fun S => min k (f S)) := by
  refine ⟨by simp [hf.1], fun A B h => min_le_min_left _ (hf.2.1 A B h), ?_⟩
  intro A B
  dsimp only
  have ha := hf.2.1 (A ∩ B) A inter_subset_left
  have hb := hf.2.1 (A ∩ B) B inter_subset_right
  have hsub := hf.2.2 A B
  omega

private theorem good_sum {ι : Type} {I : Finset ι} {f : ι → Fee}
    (hf : ∀ i, good (f i)) : good (fun S => ∑ i ∈ I, f i S) := by
  refine ⟨sum_eq_zero (fun i _ => (hf i).1), ?_, ?_⟩
  · exact fun A B h => sum_le_sum fun i _ => (hf i).2.1 A B h
  · intro A B
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (hf i).2.2 A B

theorem reference_good (q r : ℕ) : good (reference q r) := by
  unfold reference pubPart active
  apply good_sum
  intro i
  apply good_cap
  apply good_count

theorem secret_good (q r : ℕ) (l : Placement) : good (secret q r l) := by
  unfold secret hidPart bucket active
  simp only [filter_filter]
  apply good_sum
  intro i
  apply good_cap
  apply good_sum
  intro t
  apply good_cap
  apply good_count

/-- Sum over labels first. Only the order at `t` can contain a copy
with label `t`, and that bucket is capped at `4*r`. -/
private theorem feature_cost {q r : ℕ} {W : Finset ℕ}
    (hw : W ⊆ Icc 1 (calT q)) (l : Placement) :
    (∑ z ∈ Icc 1 (calT q), hidPart q r l W (order q r l z)) ≤ W.card * (4*r) := by
  unfold hidPart
  refine (sum_le_sum fun _ _ => min_le_right _ _).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ W, 4*r := by
      refine sum_le_sum fun t ht => ?_
      rw [sum_eq_single_of_mem t (hw ht)]
      · exact min_le_left _ _
      · intro z _ hne
        have he : bucket (active W (order q r l z)) l t = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
          obtain ⟨ha, hlabel⟩ := mem_filter.mp hj
          have hz := (mem_filter.mp (mem_filter.mp ha).1).2
          exact hne (hz.symm.trans hlabel)
        simp [he]
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

theorem secret_cost {q r : ℕ} (hq : 2 ≤ q) (l : Placement) :
    cost q r (secret q r l) l ≤ 12 * ecost q r := by
  unfold cost secret
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ family q, (3 * (baseD q * q)) * (4*r) := by
      refine sum_le_sum fun i hi =>
        (feature_cost (feature_mem hq hi) l).trans (Nat.mul_le_mul_right _ ?_)
      have hs : (feature q i).card ≤ baseD q + baseD q * (2*q) :=
        sample_size (scale_ok hq) (mem_product.mp hi).1 (mem_product.mp hi).2
      have hq' := Nat.le_mul_of_pos_right (baseD q) (by omega : 0 < q)
      rw [mul_left_comm (baseD q) 2] at hs
      omega
    _ = _ := by
      rw [sum_const, Nat.nsmul_eq_mul, ecost]
      ring

end
end JRP.Oracle
