module
public import SFM.Bucket
public import SFM.PermutationClock

/-!
# Sampling a stable sort from two monotone prefix sums

Let A_k be the items of key at least k and P an initial segment of
the source order. Two cumulative weights depend on the source greedy
prices of P ∩ A_k, and on a constant number of function values.
Both have nonnegative increments. Their difference at key k gives
exactly the price change of that item under the stable sort.

For membership counts as keys the sum of all weights is at most twice
the initial mask residual. A set of masks is indexed by a finite type
to allow arbitrary repetitions.
-/

@[expose] public section
noncomputable section
namespace SFM.CountSort

open Finset Widths SignBase Greedy

variable {α β ι : Type*} [LinearOrder β]

/-- Decreasing natural-number keys with source order as the tie rule. -/
def sorted (r : α ↪ β) (k : α → ℕ) : α ↪ ℕᵒᵈ ×ₗ β :=
  ⟨fun i ↦ toLex (OrderDual.toDual (k i), r i), fun _ _ h ↦
    r.injective (congrArg Prod.snd (toLex.injective h))⟩

theorem sorted_lt (r : α ↪ β) (k : α → ℕ) (i j : α) :
    sorted r k i < sorted r k j ↔ k j < k i ∨ k i = k j ∧ r i < r j := by
  exact Prod.Lex.toLex_lt_toLex

variable [Fintype α] [DecidableEq α] {f : Finset α → ℝ}

/-- The prefix strictly before the selected item. -/
def prior (r : α ↪ β) (i : α) := univ.filter fun j ↦ r j < r i

omit [DecidableEq α] in
@[simp] theorem mem_prior (r : α ↪ β) (i j : α) :
    j ∈ prior r i ↔ r j < r i := by simp [prior]

def top (k : α → ℕ) (c : ℕ) := univ.filter fun i ↦ c ≤ k i

omit [DecidableEq α] in
@[simp] theorem mem_top (k : α → ℕ) (c : ℕ) (i : α) :
    i ∈ top k c ↔ c ≤ k i := by simp [top]

theorem prior_sorted (r : α ↪ β) (k : α → ℕ) (i : α) :
    prior (sorted r k) i = prior r i ∩ top k (k i) ∪ top k (k i + 1) := by
  ext j
  simp only [mem_prior, sorted_lt, mem_union, mem_inter, mem_top]
  constructor
  · rintro (h | ⟨he,h⟩)
    · exact Or.inr h
    · exact Or.inl ⟨h,he.ge⟩
  · rintro (⟨h,he⟩ | h)
    · exact he.eq_or_lt.elim (fun h' ↦ Or.inr ⟨h'.symm,h⟩) Or.inl
    · exact Or.inl h

theorem sorted_price (r : α ↪ β) (k : α → ℕ) (f : Finset α → ℝ) (i : α) :
    let P := prior r i ∩ top k (k i) ∪ top k (k i + 1)
    greedyOn (sorted r k) f univ i = f (insert i P) - f P := by
  change f (insert i (prior (sorted r k) i)) - f (prior (sorted r k) i) = _
  rw [prior_sorted]

theorem tight (r : α ↪ β) (k : α → ℕ) (he : f ∅ = 0) (c : ℕ) :
    ∑ i ∈ top k c, greedyOn (sorted r k) f univ i = f (top k c) := by
  rw [greedyOn_prefix (sorted r k) f, he, sub_zero]
  intro i hi j hji
  rw [mem_top] at hi ⊢
  rw [sorted_lt] at hji
  omega

/-- The positive cumulative weight. -/
def left (f : Finset α → ℝ) (y : α → ℝ) (k : α → ℕ) (c : ℕ) (P : Finset α) :=
  f (P ∩ top k c) - ∑ i ∈ P ∩ top k c, y i

/-- The negative cumulative weight. -/
def right (f : Finset α → ℝ) (y : α → ℝ) (k : α → ℕ) (c : ℕ) (P : Finset α) :=
  f (P ∩ top k c) - (∑ i ∈ P ∩ top k (c+1), y i) -
    f (P ∩ top k c ∪ top k (c+1)) + f (top k (c+1))

theorem initial (he : f ∅ = 0) (y : α → ℝ) (k : α → ℕ) (c : ℕ) :
    left f y k c ∅ = 0 ∧ right f y k c ∅ = 0 := by
  simp [left, right, he]

theorem final (f : Finset α → ℝ) (y : α → ℝ) (k : α → ℕ) (c : ℕ) :
    left f y k c univ = residual f y (top k c) ∧
    right f y k c univ = residual f y (top k (c+1)) := by
  have hsub : top k (c+1) ⊆ top k c := by
    intro i hi
    rw [mem_top] at hi ⊢
    omega
  simp only [left, right, residual, univ_inter, union_eq_left.mpr hsub]
  ring_nf
  trivial

omit [Fintype α] in
private theorem dr (hf : IsSubmodular f) {S T : Finset α} (hst : S ⊆ T) {i : α} (hi : i ∉ T) :
    f (insert i T) - f T ≤ f (insert i S) - f S := by
  have h := hf (insert i S) T
  rw [insert_union, union_eq_right.mpr hst, insert_inter_of_notMem hi,
    inter_eq_left.mpr hst] at h
  exact sub_le_sub_iff.mpr h

def jump (F : Finset α → ℝ) (r : α ↪ β) (i : α) : ℝ :=
  F (insert i (prior r i)) - F (prior r i)

/-- Both prefix masses can be sampled by bisection. A positive and
negative reading at the same key may cancel. -/
theorem increments (hf : IsSubmodular f) (r : α ↪ β) (k : α → ℕ) (c : ℕ) (i : α) :
    let y := greedyOn r f univ
    let a := jump (left f y k c) r i
    let b := jump (right f y k c) r i
    0 ≤ a ∧ 0 ≤ b ∧ a - b =
      if k i = c then greedyOn (sorted r k) f univ i - y i else 0 := by
  dsimp only
  let y := greedyOn r f univ
  have hp : i ∉ prior r i := by simp
  have hn (c : ℕ) : i ∉ prior r i ∩ top k c := fun h ↦ hp (mem_inter.mp h).1
  have h₁ : y i ≤ f (insert i (prior r i ∩ top k c)) - f (prior r i ∩ top k c) :=
    dr hf inter_subset_left hp
  rcases lt_trichotomy (k i) c with hl | he | hg
  · have h : i ∉ top k c := by simp only [mem_top]; omega
    have h' : i ∉ top k (c+1) := by simp only [mem_top]; omega
    simp only [jump, left, right, insert_inter_of_notMem h,
      insert_inter_of_notMem h', ite_eq_right hl.ne, sub_self, le_refl, and_self]
  · subst c
    have hi : i ∈ top k (k i) := by simp
    have hj : i ∉ top k (k i+1) := by simp
    have hu : i ∉ prior r i ∩ top k (k i) ∪ top k (k i+1) :=
      fun h ↦ (mem_union.mp h).elim (hn _) hj
    have h₂ := dr hf (subset_union_left (s₁ := prior r i ∩ top k (k i))) hu
    change greedyOn r f univ i ≤ _ at h₁
    simp only [jump, left, right, insert_inter_of_mem hi, insert_inter_of_notMem hj,
      sum_insert (hn _), insert_union, ite_true, sorted_price]
    constructor
    · linarith only [h₁]
    constructor
    · linarith only [h₂]
    ring
  · have hi : i ∈ top k c := by simp only [mem_top]; omega
    have hj : i ∈ top k (c+1) := by simp only [mem_top]; omega
    have hu : i ∈ prior r i ∩ top k c ∪ top k (c+1) := mem_union_right _ hj
    change greedyOn r f univ i ≤ _ at h₁
    simp only [jump, left, right, insert_inter_of_mem hi, insert_inter_of_mem hj,
      sum_insert (hn _), insert_union, insert_eq_of_mem hu, ite_eq_right hg.ne']
    constructor
    · linarith only [h₁]
    constructor
    · linarith only [h₁]
    ring

variable [Fintype ι] (M : ι → Finset α)

def count (i : α) := (univ.filter fun m ↦ i ∈ M m).card

def energy (f : Finset α → ℝ) (y : α → ℝ) := ∑ m, residual f y (M m)

omit [DecidableEq α] in
theorem energy_nonneg {y : α → ℝ} (hy : IsBase f y) : 0 ≤ energy M f y :=
  sum_nonneg fun m _ ↦ residual_nonneg hy (M m)

theorem energy_eq (f : Finset α → ℝ) (y : α → ℝ) :
    energy M f y = ∑ m, f (M m) - ∑ i, (count M i : ℝ) * y i := by
  unfold energy residual
  rw [sum_sub_distrib]
  congr 1
  calc
    _ = ∑ m, ∑ i, if i ∈ M m then y i else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl

omit [Fintype α] in
theorem count_bound (i : α) : count M i ≤ Fintype.card ι :=
  (card_filter_le _ _).trans (le_of_eq card_univ)

theorem threshold_sum (v : α → ℝ) :
    ∑ c ∈ range (Fintype.card ι), ∑ i ∈ top (count M) (c+1), v i =
      ∑ i, (count M i : ℝ) * v i := by
  simp only [top, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h : (range (Fintype.card ι)).filter (fun c ↦ c+1 ≤ count M i) = range (count M i) := by
    ext c
    simp only [mem_filter, mem_range]
    have := count_bound M i
    omega
  rw [← sum_filter, h, sum_const, card_range, nsmul_eq_mul]

theorem mask_total (r : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0) :
    ∑ c ∈ range (Fintype.card ι),
      residual f (greedyOn r f univ) (top (count M) (c+1)) ≤
      energy M f (greedyOn r f univ) := by
  let s := sorted r (count M)
  have hn := energy_nonneg M (isBase_greedyOn s hf he)
  rw [energy_eq] at hn ⊢
  unfold residual
  rw [sum_sub_distrib, threshold_sum]
  have hs : (∑ c ∈ range (Fintype.card ι), f (top (count M) (c+1))) =
      ∑ i, (count M i : ℝ) * greedyOn s f univ i := by
    rw [← threshold_sum]
    exact sum_congr rfl fun c _ ↦ (tight r (count M) he (c+1)).symm
  rw [hs]
  linarith only [hn]

theorem cost (r : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0) :
    let y := greedyOn r f univ
    let k := count M
    ∑ c ∈ range (Fintype.card ι + 1), (left f y k c univ + right f y k c univ) ≤
      2 * energy M f y := by
  dsimp only
  let y := greedyOn r f univ
  let k := count M
  let e (c : ℕ) := residual f y (top k c)
  have hzero : top k 0 = univ := by ext i; simp
  have hend : top k (Fintype.card ι + 1) = ∅ := by
    ext i
    have := count_bound M i
    simp only [notMem_empty, mem_top, iff_false]
    unfold k
    omega
  have ha : e 0 = 0 := by
    unfold e
    rw [hzero, residual_univ (isBase_greedyOn r hf he)]
  have hb : e (Fintype.card ι + 1) = 0 := by
    unfold e
    rw [hend]
    simp [residual, he]
  simp only [(final f _ _ _).1, (final f _ _ _).2]
  change ∑ c ∈ range (Fintype.card ι + 1), (e c + e (c+1)) ≤ 2 * energy M f y
  rw [sum_add_distrib, sum_range_succ' e, ha, add_zero, sum_range_succ (fun c ↦ e (c+1)),
    hb, add_zero, ← two_mul]
  exact mul_le_mul_of_nonneg_left (mask_total M r hf he) zero_le_two

/-- The cumulative formulas telescope over every source interval prefix. -/
theorem jump_sum (F : Finset α → ℝ) (r : α ↪ β) (P : Finset α)
    (hp : ∀ i ∈ P, ∀ j, r j < r i → j ∈ P) :
    ∑ i ∈ P, jump F r i = F P - F ∅ :=
  greedyOn_prefix r F hp

/-- It suffices to use occupied counts. Summing the signed jump weights
then gives every coordinate of the price change. -/
theorem change (hf : IsSubmodular f) (r : α ↪ β) (k : α → ℕ) (C : Finset ℕ)
    (hc : ∀ i, k i ∈ C) (i : α) :
    let y := greedyOn r f univ
    ∑ c ∈ C, (jump (left f y k c) r i - jump (right f y k c) r i) =
      greedyOn (sorted r k) f univ i - y i := by
  dsimp only
  simp_rw [fun c ↦ (increments hf r k c i).2.2]
  rw [sum_ite_eq, ite_eq_left (hc _)]

theorem occupied_cost (r : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0) :
    let y := greedyOn r f univ
    let k := count M
    ∑ c ∈ univ.image k, (left f y k c univ + right f y k c univ) ≤
      2 * energy M f y := by
  dsimp only
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (cost M r hf he)
  · intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact mem_range.mpr (Nat.lt_succ_of_le (count_bound M i))
  · intro c _ _
    rw [(final f _ _ _).1,(final f _ _ _).2]
    have hy := isBase_greedyOn r hf he
    exact add_nonneg (residual_nonneg hy _) (residual_nonneg hy _)

end SFM.CountSort
