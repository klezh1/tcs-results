module

public import Sketch.Hide

/-! A rank with a capacity on one hidden part, truncated to a fixed total rank. -/

@[expose] public section
namespace Sketch.Lower
open Finset
open scoped Classical
noncomputable section

private theorem truncate_submod (m : ℕ) {u i x y : ℕ}
    (hs : u + i ≤ x + y) (hx : i ≤ x) (hy : i ≤ y) :
    min m u + min m i ≤ min m x + min m y := by
  omega

theorem plain_rank {ι : Type} (m : ℕ) : IsRank (plain (ι := ι) m) := by
  refine ⟨by simp [plain], fun _ => min_le_right _ _, ?_, ?_⟩
  · exact fun _ _ h => min_le_min le_rfl (card_le_card h)
  · intro X Y
    exact truncate_submod m (card_union_add_card_inter X Y).le
      (card_le_card inter_subset_left) (card_le_card inter_subset_right)

private theorem pool_eq {ι : Type} (m b : ℕ) (H X : Finset ι) :
    pool m b H X = min m (plain b (X ∩ H) + (X \ H).card) := by
  unfold pool plain
  rw [min_assoc, ← card_inter_add_card_sdiff X H, min_add_add_right, min_comm _ b]

theorem pool_rank {ι : Type} (m b : ℕ) (H : Finset ι) : IsRank (pool m b H) := by
  have hmono (X Y : Finset ι) (h : X ⊆ Y) :
      plain b (X ∩ H) + (X \ H).card ≤ plain b (Y ∩ H) + (Y \ H).card :=
    Nat.add_le_add ((plain_rank b).2.2.1 _ _ (inter_subset_inter h (Subset.refl H)))
      (card_le_card (sdiff_subset_sdiff_left H h))
  refine ⟨by simp [pool, plain], ?_, ?_, ?_⟩
  · exact fun X => (min_le_left _ _).trans ((plain_rank m).2.1 X)
  · intro X Y h
    rw [pool_eq, pool_eq]
    exact min_le_min le_rfl (hmono X Y h)
  · intro X Y
    rw [pool_eq, pool_eq, pool_eq, pool_eq]
    refine truncate_submod m ?_ (hmono _ _ inter_subset_left) (hmono _ _ inter_subset_right)
    have he : (X ∩ Y) \ H = (X \ H) ∩ (Y \ H) := by
      ext i
      simp only [mem_sdiff, mem_inter]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩
    rw [union_inter_distrib_right, inter_inter_distrib_right X Y H,
      union_sdiff_distrib, he, add_add_add_comm, add_add_add_comm _ (X \ H).card]
    exact Nat.add_le_add ((plain_rank b).2.2.2 (X ∩ H) (Y ∩ H))
      (card_union_add_card_inter (X \ H) (Y \ H)).le

/-- A single set of size m witnesses every hidden pool that changes a given query.
Extend short queries and restrict long queries before seeing the hidden set. -/
theorem changed_subset {ι : Type} [Fintype ι] {m : ℕ} (hm : m ≤ Fintype.card ι)
    (X : Finset ι) :
    ∃ Y : Finset ι, Y.card = m ∧ ∀ (b : ℕ) (H : Finset ι),
      pool m b H X ≠ plain m X → b < (Y ∩ H).card := by
  rcases le_total X.card m with h | h
  · obtain ⟨Y, hXY, hY⟩ := exists_superset_card_eq h hm
    refine ⟨Y, hY, fun b H hne => ?_⟩
    have hsub := card_le_card (inter_subset_inter hXY (Subset.refl H))
    have hcard := card_inter_add_card_sdiff X H
    unfold pool plain at hne
    omega
  · obtain ⟨Y, hYX, hY⟩ := exists_subset_card_eq h
    refine ⟨Y, hY, fun b H hne => ?_⟩
    have hsub := card_le_card (sdiff_subset_sdiff_left H hYX)
    have hcard := card_inter_add_card_sdiff Y H
    unfold pool plain at hne
    omega

end
end Sketch.Lower
