module

public import JRP.Projection

/-!
Counting billed dates in a physical test. The size bound counts shared
marks once. The lower bound charges projected scores to disjoint child
sectors.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

/-- Each projected output requires a physical date in its own sector. -/
theorem bill_lower {m B a q : ℕ} {F : Rule}
    (hB : 2 ≤ B) (hm : 0 < m)
    (hF : IsSel q (horizon (dom m B) a) F)
    {x : Seq} (hx : x ∈ paths (dom m B) a)
    {t : Seq × Seq} (ht : t ∈ trials m B) :
    (∑ c ∈ range a, value m B q (along (dom m B) a (child x (terminal m B t.2) c) F) t)
      ≤ (bill q F (sample m B a x t)).card := by
  have hy := valid_trial hB ht
  have hr : 2 ≤ terminal m B t.2 := by
    obtain ⟨hpos, hlt⟩ := hy.2.1 0 hm
    omega
  let part := fun c =>
    bill q F (sample m B a x t) ∩ sector (dom m B) a x (terminal m B t.2) c
  have hd : (range a : Set ℕ).PairwiseDisjoint part := by
    intro c _ e _ hne
    exact (sectors_disjoint hne).mono inter_subset_right inter_subset_right
  calc
    _ ≤ ∑ c ∈ range a, (part c).card := by
      apply sum_le_sum
      intro c hc
      exact (card_le_card (sector_bill hx hF hy hr (mem_range.mp hc))).trans card_image_le
    _ = ((range a).biUnion part).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)

/-- At most one mark per shared level and at most `m` marks per child. -/
theorem sample_size {m B a : ℕ} (_hB : 2 ≤ B)
    {x : Seq} (_hx : x ∈ paths (dom m B) a)
    {t : Seq × Seq} (_ht : t ∈ trials m B) :
    (sample m B a x t).card ≤ dom m B + a*m := by
  unfold sample test
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_) ?_)
  · rw [Nat.card_Icc]
    unfold terminal
    omega
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _c ∈ range a, m := by
        apply sum_le_sum
        intro c _
        exact card_image_le.trans (card_image_le.trans_eq (card_range m))
      _ = a*m := by rw [sum_const, card_range, Nat.nsmul_eq_mul]

/-- All marks, shared or in a child sector, are physical dates. -/
theorem sample_mem {m B a : ℕ} (hB : 2 ≤ B)
    {x : Seq} (hx : x ∈ paths (dom m B) a)
    {t : Seq × Seq} (ht : t ∈ trials m B) :
    sample m B a x t ⊆ Icc 1 (horizon (dom m B) a) := by
  have hy := valid_trial hB ht
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨hri, hiD⟩ := mem_Icc.mp hi
    have hr : 1 ≤ terminal m B t.2 := Nat.succ_pos _
    exact pt_mem hx (mem_Icc.mpr ⟨hr.trans hri, hiD⟩)
  · obtain ⟨c, hc, hz⟩ := mem_biUnion.mp hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    obtain ⟨hpos, hlt⟩ := hy.2.1 k (mem_range.mp hk)
    exact pt_mem (child_path hx hy.1 (mem_range.mp hc))
      (mem_Icc.mpr ⟨hpos, hlt.le.trans hy.1⟩)

end
end JRP
