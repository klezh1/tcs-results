module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
A transfer principle for exact oracle problems. Every time a policy fails on
a row we double the weight of that row. A policy with weighted error at most
one quarter makes the sum of weights grow by a factor of at most 5/4.
A row missed on more than a third of the rounds grows strictly faster.

The length is chosen to be a power of two, so uniform selection of one
policy uses a fixed number of fair bits. No distribution is needed on the
possibly infinite space of real inputs.
-/

@[expose] public section

namespace SFM.Transfer

open Finset
open scoped Classical

noncomputable section

variable {ι : Type*} {T : Type*}

/-- Binary loss of a pure strategy on one input. -/
def loss (ok : T → ι → Prop) (t : T) (i : ι) : ℕ := if ok t i then 0 else 1

/-- Number of failures in a list, counting each occurrence separately. -/
def misses (ok : T → ι → Prop) (L : List T) (i : ι) : ℕ :=
  (L.map (fun t => loss ok t i)).sum

/-- A distributional guarantee for every nonnegative integer weighting. -/
def Quarter [Fintype ι] (ok : T → ι → Prop) : Prop :=
  ∀ w : ι → ℕ, ∃ t : T, 4 * ∑ i, w i * loss ok t i ≤ ∑ i, w i

private theorem doubling (ok : T → ι → Prop) (L : List T) (t : T) (i : ι) :
    2 ^ misses ok (t :: L) i =
      2 ^ misses ok L i + 2 ^ misses ok L i * loss ok t i := by
  simp only [misses, List.map_cons, List.sum_cons, pow_add, loss]
  split <;> ring

private theorem build [Fintype ι] (ok : T → ι → Prop) (hq : Quarter ok) (k : ℕ) :
    ∃ L : List T, L.length = k ∧
      4 ^ k * ∑ i, 2 ^ misses ok L i ≤ 5 ^ k * Fintype.card ι := by
  induction k with
  | zero => exact ⟨[], by simp [misses]⟩
  | succ k ih =>
    obtain ⟨L, hlen, hsum⟩ := ih
    obtain ⟨t, ht⟩ := hq (fun i => 2 ^ misses ok L i)
    refine ⟨t :: L, by simp [hlen], ?_⟩
    rw [pow_succ, pow_succ, mul_assoc, mul_right_comm (5 ^ k), ← mul_assoc]
    simp only [doubling, sum_add_distrib]
    nlinarith [Nat.mul_le_mul_left (4 ^ k) ht]

private theorem ratio (k : ℕ) : (125 + k) * 125 ^ k ≤ 125 * 128 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (125 + (k + 1)) * 125 ≤ (125 + k) * 128 := by omega
    rw [pow_succ, pow_succ]
    calc
      _ = (125 + (k + 1)) * 125 * 125 ^ k := by ring
      _ ≤ (125 + k) * 128 * 125 ^ k := Nat.mul_le_mul_right _ h
      _ = (125 + k) * 125 ^ k * 128 := by ring
      _ ≤ 125 * 128 ^ k * 128 := Nat.mul_le_mul_right 128 ih
      _ = _ := by ring

private theorem large_rounds (m : ℕ) :
    ∃ b : ℕ, 125 ^ (2 ^ b) * m ^ 3 < 128 ^ (2 ^ b) := by
  refine ⟨125 * m ^ 3, ?_⟩
  let k := 2 ^ (125 * m ^ 3)
  have hk : 125 * m ^ 3 < k := Nat.lt_two_pow_self
  have hp : 0 < 125 ^ k := Nat.pow_pos (by decide)
  have h := Nat.mul_lt_mul_of_pos_right (show 125 * m ^ 3 < 125 + k by omega) hp
  have hh : 125 * (125 ^ k * m ^ 3) < 125 * 128 ^ k := by
    rw [show 125 * (125 ^ k * m ^ 3) = 125 * m ^ 3 * 125 ^ k by ring]
    exact lt_of_lt_of_le h (ratio k)
  exact (Nat.lt_of_mul_lt_mul_left hh)

/-- A dyadic uniform mixture guaranteeing at most one third failures on
every row, obtained with no compactness or minimax theorem. -/
theorem dyadic_ensemble [Fintype ι] (ok : T → ι → Prop) (hq : Quarter ok) :
    ∃ (b : ℕ) (L : List T), L.length = 2 ^ b ∧
      ∀ i, 3 * misses ok L i ≤ L.length := by
  obtain ⟨b, hb⟩ := large_rounds (Fintype.card ι)
  let k := 2 ^ b
  obtain ⟨L, hlen, hsum⟩ := build ok hq k
  refine ⟨b, L, hlen, fun i => ?_⟩
  have hi : 4 ^ k * 2 ^ misses ok L i ≤ 5 ^ k * Fintype.card ι :=
    le_trans (Nat.mul_le_mul_left _ (single_le_sum (f := fun j => 2 ^ misses ok L j)
      (fun _ _ => Nat.zero_le _) (mem_univ i))) hsum
  by_contra bad
  have he : k ≤ misses ok L i * 3 := by omega
  have hu := Nat.pow_le_pow_left hi 3
  rw [mul_pow, mul_pow, ← pow_mul 4, ← pow_mul 5, ← pow_mul 2, Nat.mul_comm k 3,
      pow_mul 4, pow_mul 5] at hu
  have hl : 128 ^ k ≤ 125 ^ k * Fintype.card ι ^ 3 := by
    calc
      128 ^ k = (4 ^ 3) ^ k * 2 ^ k := by rw [← mul_pow, show (4:ℕ)^3 * 2 = 128 by decide]
      _ ≤ _ := le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)) hu
  exact (not_lt_of_ge hl) hb

/-! ## Adaptive trees with finite observations -/

/-- A plan with at most `d` oracle calls on every branch. -/
inductive Plan (Q A Y : Type) : ℕ → Type
  | output {d} (y : Y) : Plan Q A Y d
  | query {d} (q : Q) (next : A → Plan Q A Y d) : Plan Q A Y (d+1)

variable {Ω Code Q A Y : Type} {d : ℕ}

/-- Replies may make comparisons across all queries so far, most recent first. -/
def run (obs : Code → List Q → A) (s : Code) (history : List Q) :
    {d : ℕ} → Plan Q A Y d → Y
  | _, .output y => y
  | _, .query q next => run obs s (q :: history) (next (obs s (q :: history)))

/-- Success depends on the full signature. Each plan sees only its replies. -/
def succeeds (tag : Ω → Code) (obs : Code → List Q → A) (valid : Code → Y → Prop)
    (t : Plan Q A Y d) (x : Ω) : Prop :=
  valid (tag x) (run obs (tag x) [] t)

/-- Finite-prior to real-input transfer. A fixed finite signature determines
the admissible observations and validity. The weighted hypothesis can use
any sampled inputs, and the resulting strategy has a hard query cap. -/
theorem finite_transfer [Finite Code] (tag : Ω → Code) (obs : Code → List Q → A)
    (valid : Code → Y → Prop)
    (h : ∀ (ι : Type) [Fintype ι] (sample : ι → Ω),
      Quarter (fun (t : Plan Q A Y d) i => succeeds tag obs valid t (sample i))) :
    ∃ (b : ℕ) (L : List (Plan Q A Y d)), L.length = 2 ^ b ∧
      ∀ x, 3 * misses (succeeds tag obs valid) L x ≤ L.length := by
  let S := Set.range tag
  let _ : Fintype S := Fintype.ofFinite _
  let sample (i : S) : Ω := Classical.choose i.property
  have hs (i : S) : tag (sample i) = i.val := Classical.choose_spec i.property
  obtain ⟨b, L, hL, hl⟩ := dyadic_ensemble _ (h S sample)
  refine ⟨b, L, hL, fun x => ?_⟩
  let i : S := ⟨tag x, x, rfl⟩
  have he : tag (sample i) = tag x := hs i
  have heq (t : Plan Q A Y d) :
      loss (succeeds tag obs valid) t x =
        loss (fun t i => succeeds tag obs valid t (sample i)) t i := by
    by_cases hv : valid (tag x) (run obs (tag x) [] t) <;> simp [loss, succeeds, he, hv]
  unfold misses
  simp_rw [heq]
  exact hl i

end

end SFM.Transfer
