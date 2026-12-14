module

public import SFM.Intervals

/-!
# Loss in a layer of block exchanges

The entering labels have nonnegative price changes and the receding labels
have nonpositive changes. An explicit
Lipschitz extension majorizes the loss on each changed coordinate. This
proves the one-layer estimate directly for the dual transport maximum.
-/

@[expose] public section

namespace SFM.Layers

open Finset SignBase Intervals Transport

variable {α : Type*} {D : α → α → ℝ}

/-- Distinct labels are allowed to have distance zero. -/
structure IsPseudometric (D : α → α → ℝ) : Prop where
  self (i : α) : D i i = 0
  symm (i j : α) : D i j = D j i
  triangle (i j k : α) : D i k ≤ D i j + D j k

theorem IsPseudometric.nonneg (hD : IsPseudometric D) (i j : α) : 0 ≤ D i j := by
  linarith only [hD.self i, hD.symm i j, hD.triangle i j i]

theorem IsPseudometric.restrict (hD : IsPseudometric D) {σ : Type*} (e : σ ↪ α) :
    IsPseudometric (fun i j => D (e i) (e j)) :=
  ⟨fun _ => hD.self _, fun _ _ => hD.symm _ _, fun _ _ _ => hD.triangle _ _ _⟩

variable [Fintype α] {a : ℝ}

/-- Extend the negative scores from labels gaining mass by taking the maximum
of their downward cones. Only the gain-to-loss pairs constrain the scores. -/
theorem exchange_potential (hD : IsPseudometric D) (ha : 0 ≤ a)
    (q p : α → ℝ) (hp : ∑ i, p i = 0)
    (hcross : ∀ i j, 0 < p i → p j < 0 → q j - q i ≤ a * D i j) :
    ∃ z : α → ℝ, (∀ i j, |z i - z j| ≤ a * D i j) ∧
      ∀ i, -q i * p i ≤ z i * p i := by
  let S := univ.filter fun i => 0 < p i
  by_cases hS : S.Nonempty
  · let z := fun i => S.sup' hS (fun k => -q k - a * D k i)
    have hmax (i : α) : ∃ k ∈ S, z i = -q k - a * D k i := exists_mem_eq_sup' hS _
    have hle (k : α) (hk : k ∈ S) (j : α) : -q k - a * D k j ≤ z j :=
      le_sup' (fun l => -q l - a * D l j) hk
    have hbound (i j : α) : z i - z j ≤ a * D i j := by
      obtain ⟨k, hk, heq⟩ := hmax i
      linarith only [heq, hle k hk j, mul_le_mul_of_nonneg_left (hD.triangle k i j) ha]
    refine ⟨z, ?_, ?_⟩
    · intro i j
      exact abs_sub_le_iff.mpr ⟨hbound i j, (hbound j i).trans_eq (by rw [hD.symm j i])⟩
    · intro i
      rcases lt_trichotomy (p i) 0 with h | h | h
      · obtain ⟨k, hk, heq⟩ := hmax i
        apply mul_le_mul_of_nonpos_right _ h.le
        linarith only [heq, hcross k i (mem_filter.mp hk).2 h]
      · simp [h]
      · have hi := hle i (mem_filter.mpr ⟨mem_univ _, h⟩) i
        rw [hD.self, mul_zero, sub_zero] at hi
        exact mul_le_mul_of_nonneg_right hi h.le
  · have hn (i : α) (_ : i ∈ univ) : p i ≤ 0 :=
      le_of_not_gt fun hi => hS ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hzero := (sum_eq_zero_iff_of_nonpos hn).mp hp
    refine ⟨0, fun i j => ?_, fun i => ?_⟩
    · simpa using mul_nonneg ha (hD.nonneg i j)
    · simp [hzero i (mem_univ _)]

/-- The loss of a zero-total price change is at most the allowed slope times
its dual transport value. -/
theorem exchange_bound (hD : IsPseudometric D) (ha : 0 ≤ a)
    (q p : α → ℝ) (hp : ∑ i, p i = 0)
    (hcross : ∀ i j, 0 < p i → p j < 0 → q j - q i ≤ a * D i j) :
    ∑ i, -q i * p i ≤ a * W D p := by
  obtain ⟨z, hz, hle⟩ := exchange_potential hD ha q p hp hcross
  exact (sum_le_sum fun i _ => hle i).trans (dot_le_mul_W hD.nonneg hp ha hz)

variable {δ δ' : Type*} [LinearOrder δ] [LinearOrder δ']
  [DecidableEq α] {f : Finset α → ℝ}

/-- A strictly increased marginal implies that at least one predecessor
moved behind the label. -/
private theorem inversion_of_increase (hf : IsSubmodular f) (r : α ↪ δ) (r' : α ↪ δ')
    {i : α} (hi : greedyOn r f univ i < greedyOn r' f univ i) :
    ∃ j, r j < r i ∧ r' i < r' j := by
  by_contra hn
  let A := univ.filter fun j => r j < r i
  let B := univ.filter fun j => r' j < r' i
  have hsub : A ⊆ B := by
    intro j hj
    obtain ⟨hj', hlt⟩ := mem_filter.mp hj
    have hne : r' j ≠ r' i := fun e => hlt.ne (congrArg r (r'.injective e))
    exact mem_filter.mpr ⟨hj', lt_of_le_of_ne
      (le_of_not_gt fun h => hn ⟨j, hlt, h⟩) hne⟩
  have hnB : i ∉ B := fun h => lt_irrefl _ (mem_filter.mp h).2
  have hs := hf (insert i A) B
  rw [insert_union, union_eq_right.mpr hsub, insert_inter_of_notMem hnB,
    inter_eq_left.mpr hsub] at hs
  exact hi.not_ge (sub_le_sub_iff.mpr hs)

variable {κ : Type*} [LinearOrder κ] {τ : κ → Type*} [∀ k, Fintype (τ k)]
  {P : κ → Finset α} {e : ∀ k, τ k ↪ α}

/-- For two orders with the same interval endpoints, every reversal involving
a label of that interval lies inside it. -/
private theorem local_inversion (hf : IsSubmodular f) (r : α ↪ δ) (r' : α ↪ δ')
    (hc : Intervals.Chain P e) (hr : Consecutive r P e) (hr' : Consecutive r' P e)
    (k : κ) (i : τ k)
    (hi : greedyOn r f univ (e k i) < greedyOn r' f univ (e k i)) :
    ∃ j : τ k, r (e k j) < r (e k i) ∧ r' (e k i) < r' (e k j) := by
  obtain ⟨j, hj, hj'⟩ := inversion_of_increase hf r r' hi
  have hi' := mem_map_of_mem (e k) (mem_univ i)
  have hm := (hr k).2 (e k i) (mem_union_right _ hi') j hj
  have hn : j ∉ P k := fun h =>
    disjoint_left.mp (hc.disjoint k) ((hr' k).1 j h (e k i) hj') hi'
  obtain ⟨l, _, rfl⟩ := mem_map.mp ((mem_union.mp hm).resolve_left hn)
  exact ⟨l, hj, hj'⟩

/-- One block exchange reverses every pair between the promoted part and
the receding part, preserving the orders within the parts. -/
def BlockSwap (r : α ↪ δ) (r' : α ↪ δ') (e : ∀ k, τ k ↪ α) (k : κ) (B : Finset (τ k)) : Prop :=
  ∀ i j : τ k, (r (e k j) < r (e k i) ∧ r' (e k i) < r' (e k j)) ↔ i ∈ B ∧ j ∉ B

private theorem local_cost (hf : IsSubmodular f) (he : f ∅ = 0)
    (r : α ↪ δ) (r' : α ↪ δ') (hc : Intervals.Chain P e)
    (hr : Consecutive r P e) (hr' : Consecutive r' P e)
    (k : κ) {B : Finset (τ k)} (hswap : BlockSwap r r' e k B)
    (q : α → ℝ) (hD : IsPseudometric D) (ha : 0 ≤ a)
    (horder : ∀ i j, r j < r i → r' i < r' j → q j - q i ≤ a * D i j) :
    let p := (greedyOn r' f univ ∘ e k) - (greedyOn r f univ ∘ e k)
    ∑ i, -q (e k i) * p i ≤ a * W (fun i j => D (e k i) (e k j)) p := by
  intro p
  have hx := restricted_base (e k) (isBase_greedyOn r hf he) (hc.disjoint k)
    (greedy_tight he r hr k).1 (greedy_tight he r hr k).2
  have hy := restricted_base (e k) (isBase_greedyOn r' hf he) (hc.disjoint k)
    (greedy_tight he r' hr' k).1 (greedy_tight he r' hr' k).2
  have hp : ∑ i, p i = 0 := by
    simp only [p, Pi.sub_apply, sum_sub_distrib, hx.2, hy.2, sub_self]
  apply exchange_bound (hD.restrict (e k)) ha (q ∘ e k) p hp
  intro i j hi hj
  obtain ⟨l, hl⟩ := local_inversion hf r r' hc hr hr' k i (sub_pos.mp hi)
  obtain ⟨m, hm, hm'⟩ := local_inversion hf r' r hc hr' hr k j (sub_neg.mp hj)
  have hiB := ((hswap i l).mp hl).1
  have hjB := ((hswap m j).mp ⟨hm', hm⟩).2
  obtain ⟨hij, hij'⟩ := (hswap i j).mpr ⟨hiB, hjB⟩
  exact horder _ _ hij hij'

/-- The loss of an actual layer of disjoint block exchanges. Outside the
listed intervals every label keeps its predecessor set. Only comparisons
that change between the two orders enter the score hypothesis. -/
theorem layer_loss (hf : IsSubmodular f) (he : f ∅ = 0)
    (r : α ↪ δ) (r' : α ↪ δ') (hc : Intervals.Chain P e)
    (hr : Consecutive r P e) (hr' : Consecutive r' P e)
    (A : Finset κ) (B : ∀ k, Finset (τ k)) (hswap : ∀ k ∈ A, BlockSwap r r' e k (B k))
    (hfixed : ∀ i ∉ A.biUnion (fun k => univ.map (e k)), ∀ j, r j < r i ↔ r' j < r' i)
    (q : α → ℝ) (hD : IsPseudometric D) (ha : 0 ≤ a)
    (horder : ∀ i j, r j < r i → r' i < r' j → q j - q i ≤ a * D i j) :
    let x := greedyOn r f univ
    let y := greedyOn r' f univ
    loss f q y ≤ loss f q x +
      a * ∑ k ∈ A, W (fun i j => D (e k i) (e k j)) ((y ∘ e k) - (x ∘ e k)) := by
  intro x y
  let S := fun k => univ.map (e k)
  have hdis (i j : κ) (hij : i < j) : Disjoint (S i) (S j) :=
    disjoint_of_subset_left (subset_union_right.trans (hc.ordered i j hij)) (hc.disjoint j)
  have hpair : (A : Set κ).PairwiseDisjoint S := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis i j h
    · exact (hdis j i h).symm
  have hout (i : α) (_ : i ∈ univ) (hi : i ∉ A.biUnion S) :
      -q i * (y i - x i) = 0 := by
    have hprev : (univ.filter fun j => r j < r i) = univ.filter (fun j => r' j < r' i) :=
      filter_congr fun j _ => hfixed i hi j
    simp [x, y, greedyOn, hprev]
  have heq : loss f q y - loss f q x = ∑ i, -q i * (y i - x i) := by
    simp only [loss, neg_mul, mul_sub, sum_neg_distrib, sum_sub_distrib]
    ring
  rw [add_comm, ← sub_le_iff_le_add, heq, ← sum_subset (subset_univ _) hout,
    sum_biUnion hpair, mul_sum]
  apply sum_le_sum
  intro k hk
  rw [show S k = univ.map (e k) from rfl, sum_map]
  exact local_cost hf he r r' hc hr hr' k (hswap k hk) q hD ha horder

end SFM.Layers
