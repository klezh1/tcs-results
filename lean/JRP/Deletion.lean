module

public import JRP.Common

/-!
# Deleting selected predecessors

All indices here refer to the original marks, even after deletion. The
decoder sends an output to the first mark weakly above it. The proof only
uses the decoder on outputs bounded above by some selected mark.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

/-- Successive score lists are nested at a common probe. -/
theorem telescope_inc {m q D r : ℕ} {F : Rule} {y : Seq} :
    ∑ j ∈ range m, (inc q D F y j r).card ≤ (scores q D F y m r).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : scores q D F y m r ⊆ scores q D F y (m+1) r := by
      apply filter_subset_filter
      apply image_subset_image
      apply powersetCard_mono
      apply union_subset_union_left
      exact image_subset_image (range_mono (Nat.le_succ m))
    rw [sum_range_succ, Nat.add_comm]
    exact (Nat.add_le_add (Nat.le_refl _) ih).trans_eq (card_sdiff_add_card_eq_card hsub)

private theorem first_inc {n q D u z : ℕ} {F : Rule} {y : Seq}
    (hF : IsSel q D F) (hu : 1 ≤ u) (hz : z ∈ scores q D F y n u) :
    ∃ j < n, z ∈ inc q D F y j u := by
  induction n with
  | zero =>
    obtain ⟨hz, hlt⟩ := mem_filter.mp hz
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hz
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hX
    have hs : X ⊆ Icc u D := by simpa [pref] using hsub
    have hd : X ⊆ Icc 1 D := by
      intro x hx
      obtain ⟨hux, hxD⟩ := mem_Icc.mp (hs hx)
      exact mem_Icc.mpr ⟨hu.trans hux, hxD⟩
    obtain ⟨x, hx, hle⟩ := (hF X hd hc).1
    exact (hlt.not_ge ((mem_Icc.mp (hs hx)).1.trans hle)).elim
  | succ n ih =>
    by_cases h : z ∈ scores q D F y n u
    · obtain ⟨j, hj, hinc⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hinc⟩
    · exact ⟨n, Nat.lt_succ_self n, mem_sdiff.mpr ⟨hz, h⟩⟩

private def decode (y : Seq) (z : ℕ) : ℕ :=
  if h : ∃ i, z ≤ y i then Nat.find h else 0

private theorem decode_spec {y : Seq} {z i : ℕ} (hi : z ≤ y i) :
    decode y z ≤ i ∧ z ≤ y (decode y z) ∧ ∀ k < decode y z, y k < z := by
  have h : ∃ i, z ≤ y i := ⟨i, hi⟩
  rw [decode, dite_eq_left h]
  exact ⟨Nat.find_min' h hi, Nat.find_spec h, fun _ hk => lt_of_not_ge (Nat.find_min h hk)⟩

private def deleted (m q D : ℕ) (F : Rule) (y : Seq) : Finset ℕ :=
  (range m).biUnion fun j => (Ioo j (m-1)).biUnion fun l =>
    if hit q D F y j l (y (l+1)) then Ico j l else ∅

private theorem card_deleted {m q D : ℕ} {F : Rule} {y : Seq} :
    (deleted m q D F y).card ≤
      ∑ j ∈ range m, ∑ l ∈ Ioo j (m-1), (l-j) * ind (hit q D F y j l (y (l+1))) := by
  unfold deleted
  refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
  refine card_biUnion_le.trans (sum_le_sum fun l _ => ?_)
  by_cases h : hit q D F y j l (y (l+1)) <;> simp [ind, h]

/-- Each surviving row supplies a score whose decoded index lies in the row. -/
private theorem survivor_score {m q D r : ℕ} {F : Rule} {y : Seq} {T : Finset ℕ}
    (hF : IsSel q D F) (hy : Valid m D y r) (hT : T ⊆ range m) (hc : T.card = q)
    (hs : ∀ a ∈ T, a ∉ deleted m q D F y) :
    ∃ z ∈ scores q D F y m r, decode y z ∈ T := by
  have hidx : ∀ {a}, a ∈ T → a < m := fun {_} ha => mem_range.mp (hT ha)
  have hcard : (T.image y).card = q := by
    rw [card_image_of_injOn, hc]
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact ((hy.2.2 a b h (hidx hb)).ne hab).elim
    · exact h
    · exact ((hy.2.2 b a h (hidx ha)).ne hab.symm).elim
  have hdom : T.image y ⊆ Icc 1 D := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨ha₁, har⟩ := hy.2.1 a (hidx ha)
    exact mem_Icc.mpr ⟨ha₁, har.le.trans hy.1⟩
  let z := F (T.image y)
  obtain ⟨x, hx, hzx⟩ := (hF _ hdom hcard).2
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have hzi : z ≤ y i := hzx
  have hrow : T.image y ⊆ pref y m ∪ Icc r D :=
    (image_subset_image hT).trans subset_union_left
  refine ⟨z, mem_filter.mpr ⟨mem_image.mpr ⟨T.image y, mem_powersetCard.mpr
    ⟨hrow, hcard⟩, rfl⟩, hzi.trans_lt (hy.2.1 i (hidx hi)).2⟩, ?_⟩
  by_contra hmiss
  let l := decode y z
  change l ∉ T at hmiss
  obtain ⟨hli, hzl, hbefore⟩ := decode_spec hzi
  have hli' : l < i := lt_of_le_of_ne hli (fun he => hmiss (he.symm ▸ hi))
  have hnext : l+1 < m := lt_of_le_of_lt hli' (hidx hi)
  have hzu : z < y (l+1) := hzl.trans_lt (hy.2.2 l (l+1) (Nat.lt_succ_self l) hnext)
  -- The suffix supplies every selected mark strictly above the missing index.
  have havail : ∀ b, (∀ a ∈ T, a < l → a < b) → z ∈ scores q D F y b (y (l+1)) := by
    intro b hb
    refine mem_filter.mpr ⟨mem_image.mpr ⟨T.image y, mem_powersetCard.mpr
      ⟨?_, hcard⟩, rfl⟩, hzu⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    by_cases hal : a < l
    · exact mem_union_left _ (mem_image.mpr ⟨a, mem_range.mpr (hb a ha hal), rfl⟩)
    have hne : a ≠ l := fun he => hmiss (he ▸ ha)
    have hla : l+1 ≤ a := by omega
    have hlow : y (l+1) ≤ y a := by
      rcases hla.eq_or_lt with he | hlt
      · exact le_of_eq (congrArg y he)
      · exact (hy.2.2 _ _ hlt (hidx ha)).le
    exact mem_union_right _ (mem_Icc.mpr ⟨hlow, (hy.2.1 a (hidx ha)).2.le.trans hy.1⟩)
  obtain ⟨j, hjl, hzj⟩ := first_inc hF (hy.2.1 _ hnext).1 (havail l fun _ _ h => h)
  have hhit : hit q D F y j l (y (l+1)) :=
    ⟨z, hzj, hbefore (l-1) (by change l-1 < l; omega), hzl⟩
  -- Survival forces every selected predecessor below j. This puts the
  -- score in the earlier list, contradicting first appearance at j.
  apply (mem_sdiff.mp hzj).2
  apply havail j
  intro a ha hal
  by_contra! hja
  apply hs a ha
  refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_biUnion.mpr
    ⟨l, mem_Ioo.mpr ⟨hjl, by omega⟩, ?_⟩⟩
  rw [ite_eq_left hhit]
  exact mem_Ico.mpr ⟨hja, hal⟩

/-- The surviving indices outside the decoded score list number fewer than q. -/
theorem deletion {m q D r : ℕ} {F : Rule} {y : Seq}
    (hF : IsSel q D F) (hy : Valid m D y r) :
    m+1 ≤ q + (scores q D F y m r).card +
      ∑ j ∈ range m, ∑ l ∈ Ioo j (m-1), (l-j) * ind (hit q D F y j l (y (l+1))) := by
  let A := deleted m q D F y
  let C := (scores q D F y m r).image (decode y)
  have hsmall : (range m \ (A ∪ C)).card < q := by
    by_contra! h
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h
    have hsub : T ⊆ range m := fun _ ha => (mem_sdiff.mp (hT ha)).1
    have hs : ∀ a ∈ T, a ∉ A := fun _ ha hA =>
      (mem_sdiff.mp (hT ha)).2 (mem_union_left _ hA)
    obtain ⟨z, hz, hdec⟩ := survivor_score hF hy hsub hc hs
    exact (mem_sdiff.mp (hT hdec)).2 (mem_union_right _ (mem_image.mpr ⟨z, hz, rfl⟩))
  have hcover : (range m).card ≤ (range m \ (A ∪ C)).card + (A ∪ C).card :=
    card_le_card_sdiff_add_card
  rw [card_range] at hcover
  have hbound := (card_union_le A C).trans
    (Nat.add_le_add card_deleted (card_image_le (f := decode y) (s := scores q D F y m r)))
  omega

end
end JRP
