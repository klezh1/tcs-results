module

public import SFM.FilterBand

/-!
# Accounting for inside insertions and crossing replacements

An unpaid crossing edge lives until its outside endpoint enters the
exceptional set, or until the final snapshot if that is earlier. In the
first case charge the outside endpoint. In the second charge the inside
endpoint. Each of the two charges is injective by the matching rule.
-/

@[expose] public section
namespace SFM.FilterEpoch
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω ι J K L T : Type*} [Fintype Ω] [Fintype L] [Fintype J] [Fintype K]
  {μ : Law Ω} {X : L → Ω → Bool} {s : Scale} {n C N : ℕ}

def chosen (S : Epoch.Selections Ω J T) (x : Ω) := univ.filter (fun i => S.active i x)

omit [Fintype Ω] in
theorem chosen_card (S : Epoch.Selections Ω J T) (x : Ω) :
    ((chosen S x).card : ℝ) = S.tally x := by
  simp only [Epoch.Selections.tally, flag, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, chosen]

/-- The matching invariant at insertion times is sufficient. The slot
stores both the inside and outside labels in this order. -/
structure Replacements (A : Finset L) (I : Finset J) (edge : J → L × L) where
  past : J → Finset L
  growing : ∀ i ∈ I, past i ⊆ A
  inside : ∀ i ∈ I, (edge i).1 ∈ past i
  outside : ∀ i ∈ I, (edge i).2 ∉ past i
  ordered : ∀ i ∈ I, ∀ j ∈ I, past i ⊆ past j ∨ past j ⊆ past i
  matching : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → past i ⊆ past j → (edge i).2 ∉ past j →
    Disjoint (ends (edge i)) (ends (edge j))

omit [Fintype L] [Fintype J] in
theorem Replacements.bound {A : Finset L} {I : Finset J} {edge : J → L × L}
    (B : Replacements A I edge) : I.card ≤ 2 * A.card := by
  have h₁ : (I.filter fun i => (edge i).2 ∈ A).card ≤ A.card := by
    apply card_le_card_of_injOn (fun i => (edge i).2)
    · exact fun _ h => (mem_filter.mp h).2
    intro i hi j hj he
    have hi' := (mem_filter.mp hi).1
    have hj' := (mem_filter.mp hj).1
    by_contra hn
    change (edge i).2 = (edge j).2 at he
    rcases B.ordered i hi' j hj' with h | h
    · have hd := B.matching i hi' j hj' hn h (he.symm ▸ B.outside j hj')
      exact disjoint_left.mp hd (show (edge i).2 ∈ ends (edge i) by simp [ends])
        (by simp [ends, he])
    · have hd := B.matching j hj' i hi' (Ne.symm hn) h (he ▸ B.outside i hi')
      exact disjoint_left.mp hd (show (edge j).2 ∈ ends (edge j) by simp [ends])
        (by simp [ends, ← he])
  have h₂ : (I.filter fun i => (edge i).2 ∉ A).card ≤ A.card := by
    apply card_le_card_of_injOn (fun i => (edge i).1)
    · exact fun i h => B.growing i (mem_filter.mp h).1 (B.inside i (mem_filter.mp h).1)
    intro i hi j hj he
    obtain ⟨hi', hi''⟩ := mem_filter.mp hi
    obtain ⟨hj', hj''⟩ := mem_filter.mp hj
    by_contra hn
    change (edge i).1 = (edge j).1 at he
    rcases B.ordered i hi' j hj' with h | h
    · have hd := B.matching i hi' j hj' hn h (fun e => hi'' (B.growing j hj' e))
      exact disjoint_left.mp hd (show (edge i).1 ∈ ends (edge i) by simp [ends])
        (by simp [ends, he])
    · have hd := B.matching j hj' i hi' (Ne.symm hn) h (fun e => hj'' (B.growing i hi' e))
      exact disjoint_left.mp hd (show (edge j).1 ∈ ends (edge j) by simp [ends])
        (by simp [ends, ← he])
  simpa only [card_filter_add_card_filter_not, two_mul] using add_le_add h₁ h₂

omit [Fintype Ω] [Fintype L] in
theorem additions_le (S R : Epoch.Selections Ω J T) (x : Ω)
    (A : Finset L) (edge : J → L × L)
    (B : Replacements A (chosen S x \ chosen R x) edge) :
    S.tally x ≤ R.tally x + 2 * A.card := by
  rw [← chosen_card, ← chosen_card]
  have h := B.bound
  have h' := card_le_card (show chosen S x ⊆ chosen R x ∪ (chosen S x \ chosen R x)
    from fun i hi => mem_union.mpr (or_iff_not_imp_left.mpr fun hh => mem_sdiff.mpr ⟨hi, hh⟩))
  exact_mod_cast h'.trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))

theorem logs_slack (F : Bounds s L n C N) : 4 * logs n C ≤ s.p 1 := by
  have h : 1 ≤ logs n C := logs_ge F.positive
  have ht := pow_le_pow_right₀ h (show 1 ≤ (3:ℕ) by decide)
  rw [pow_one] at ht
  exact le_trans (by linarith : 4 * logs n C ≤ 14 * logs n C ^ 3) F.large

/-- The order need not follow the key type. A sorted list of paid
occurrences includes repetitions of the same pair at different slots. -/
structure Inserted (A : Finset L) (I : Finset K) (edge : K → L × L) where
  order : List K
  complete : order.toFinset = I
  unique : order.Nodup
  history : Crossing.History A (order.map edge)

omit [Fintype K] in
theorem Inserted.bound (F : Bounds s L n C N) {A : Finset L} {I : Finset K}
    {edge : K → L × L} (B : Inserted A I edge) :
    (I.card : ℝ) ≤ s.p 1 * A.card := by
  have h₁ := Crossing.insertion_bound B.history
  rw [List.length_map, ← List.toFinset_card_of_nodup B.unique, B.complete] at h₁
  have h₂ := label_log_le (C := C) F.positive ((card_le_univ A).trans F.labels)
  refine (Nat.cast_le.mpr h₁).trans ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 4 by norm_num)).trans (logs_slack F))
    (Nat.cast_nonneg (α := ℝ) A.card)]

def combined (S : Epoch.Selections Ω J T) (R : Epoch.Selections Ω K T) :
    Epoch.Selections Ω (J ⊕ K) T where
  view := Sum.elim S.view R.view
  active := Sum.elim S.active R.active
  publicChoice i := by
    cases i with
    | inl j => exact S.publicChoice j
    | inr k => exact R.publicChoice k

omit [Fintype Ω] in
theorem combined_tally (S : Epoch.Selections Ω J T) (R : Epoch.Selections Ω K T) (a : Ω) :
    (combined S R).tally a = S.tally a + R.tally a := by
  rw [Epoch.Selections.tally, Fintype.sum_sum_type]
  rfl

end
end SFM.FilterEpoch
