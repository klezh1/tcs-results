module

public import SFM.Core
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Selecting a short family of subsets

A Bernoulli draw at the correct dyadic rate hits one specified inner
ball while missing the opposite outer ball with probability at least
one in 32.  A finite first-moment argument then gives a deterministic
list, short enough to use even when every coordinate has to be stored.
-/

@[expose] public section
namespace SFM.Sparse
open Finset
open scoped Classical
noncomputable section

def levels (n : ℕ) := Nat.clog 2 n + 1

abbrev Slot (n : ℕ) := Fin (levels n) × Fin (128 * levels n)

theorem slot_card (n : ℕ) : Fintype.card (Slot n) = 128 * (levels n) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem levels_pos (n : ℕ) : 0 < levels n := Nat.succ_pos _

theorem pow_levels (n : ℕ) : n < 2 ^ levels n := by
  have ht := Nat.le_pow_clog (show 1 < 2 by decide) n
  have hp : 0 < 2 ^ Nat.clog 2 n := pow_pos (by decide) _
  rw [levels, pow_succ]
  omega

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace Selection

private def rate (k : ℕ) := 1 / (16 * (2 : ℝ)^k)

private theorem rate_bounds (k : ℕ) : 0 < rate k ∧ rate k ≤ 1 := by
  have h : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨by unfold rate; positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private def flip (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private def draw (p : ℝ) (s : α → Bool) : ℝ := ∏ x, flip p (s x)

omit [DecidableEq α] in
private theorem draw_nonneg {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1) (s : α → Bool) :
    0 ≤ draw p s := by
  apply prod_nonneg
  intro x _
  unfold flip
  split
  · exact hp
  · exact sub_nonneg.mpr hle

private theorem draw_total (p : ℝ) :
    ∑ s : α → Bool, draw p s = 1 := by
  unfold draw
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => flip p b)]
  simp [flip]

private def only (T : Finset α) (x : α) (s : α → Bool) :=
  ∀ y ∈ T, s y = decide (y = x)

private def restrict (p : ℝ) (T : Finset α) (x y : α) (b : Bool) :=
  if y ∈ T → b = decide (y = x) then flip p b else 0

private theorem product_only (p : ℝ) (T : Finset α) (x : α) (s : α → Bool) :
    ∏ y, restrict p T x y (s y) = if only T x s then draw p s else 0 := by
  split
  · rename_i hs
    apply prod_congr rfl
    intro y _
    exact ite_eq_left (hs y)
  · rename_i h
    unfold only at h
    push Not at h
    obtain ⟨y, hy, hn⟩ := h
    exact prod_eq_zero (mem_univ y) (ite_eq_right (fun e => hn (e hy)))

omit [Fintype α] in
private theorem sum_restrict (p : ℝ) (T : Finset α) (x y : α) :
    ∑ b : Bool, restrict p T x y b =
      if y ∈ T then (if y = x then p else 1 - p) else 1 := by
  by_cases hy : y ∈ T
  · by_cases e : y = x
    · subst y
      simp [restrict, flip, hy]
    · simp [restrict, flip, hy, e]
  · simp [restrict, flip, hy]

private theorem only_mass (p : ℝ) (T : Finset α) {x : α} (hx : x ∈ T) :
    ∑ s : α → Bool, (if only T x s then draw p s else 0) =
      p * (1 - p) ^ (T.erase x).card := by
  simp_rw [← product_only]
  rw [← Fintype.prod_sum (restrict p T x)]
  simp_rw [sum_restrict]
  have ht : ∏ y, (if y ∈ T then (if y = x then p else 1 - p) else 1) =
      ∏ y ∈ T, (if y = x then p else 1 - p) := by
    rw [← prod_subset (subset_univ T) (fun y _ hy => ite_eq_right hy)]
    exact prod_congr rfl fun y hy => ite_eq_left hy
  rw [ht, ← prod_erase_mul _ _ hx, mul_comm p, ite_eq_left rfl]
  congr 1
  rw [← prod_const]
  exact prod_congr rfl fun y hy => ite_eq_right (mem_erase.mp hy).1

private theorem miss_power {p : ℝ} (_hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    1 - n * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp'))
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg p)]

/-- A deterministic event on subsets, represented by their characteristic functions. -/
def success (A B : Finset α) (s : α → Bool) : Prop :=
  (∃ x ∈ A, s x = true) ∧ ∀ y ∈ B, s y = false

omit [Fintype α] in
private theorem only_success {A B : Finset α} (hab : Disjoint A B) {s : α → Bool}
    {x : α} (hx : x ∈ A) (he : only (A ∪ B) x s) : success A B s := by
  refine ⟨⟨x, hx, by simpa using he x (mem_union_left _ hx)⟩, fun y hy => ?_⟩
  have hne : y ≠ x := by
    rintro rfl
    exact disjoint_left.mp hab hx hy
  simpa only [decide_eq_false hne] using he y (mem_union_right _ hy)

private theorem count_only {A B : Finset α} (hab : Disjoint A B) (s : α → Bool)
    {p : ℝ} (hn : 0 ≤ draw p s) :
    ∑ x ∈ A, (if only (A ∪ B) x s then draw p s else 0) ≤
      if success A B s then draw p s else 0 := by
  by_cases hex : ∃ x ∈ A, only (A ∪ B) x s
  · obtain ⟨x, hx, hx'⟩ := hex
    rw [sum_eq_single_of_mem x hx, ite_eq_left hx', ite_eq_left (only_success hab hx hx')]
    intro y _ hne
    apply ite_eq_right
    intro hy
    have ht := hx' x (mem_union_left _ hx)
    have hf := hy x (mem_union_left _ hx)
    simp [hne.symm] at ht hf
    exact Bool.false_ne_true (hf.symm.trans ht)
  · push Not at hex
    rw [sum_eq_zero (fun x hx => ite_eq_right (hex x hx))]
    split <;> simp [hn]

/-- Ball-size and disjointness conditions at a fixed dyadic draw rate. -/
structure Fits (k : ℕ) (A B : Finset α) : Prop where
  separate : Disjoint A B
  lower : 2 ^ k ≤ A.card
  upper : A.card < 2 ^ (k + 1)
  other : B.card ≤ 2 * A.card

private theorem single_hit {A B : Finset α} {k : ℕ} (h : Fits k A B) :
    1 / 32 ≤ ∑ s : α → Bool, (if success A B s then draw (rate k) s else 0) := by
  obtain ⟨hp, hp'⟩ := rate_bounds k
  apply le_trans _ (sum_le_sum fun s _ => count_only h.separate s (draw_nonneg hp.le hp' s))
  rw [sum_comm]
  have hq : 0 < (16 : ℝ) * 2 ^ k := by positivity
  calc
    _ ≤ (A.card : ℝ) * (rate k * (1/2)) := by
      have ht : (2 : ℝ)^k ≤ A.card := by exact_mod_cast h.lower
      unfold rate
      field_simp
      linarith only [ht]
    _ = ∑ _ ∈ A, rate k * (1/2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      rw [only_mass _ _ (mem_union_left _ hx)]
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply le_trans _ (miss_power hp.le hp' _)
      have hu := card_le_card (erase_subset x (A ∪ B))
      have hm := card_union_le A B
      have ha := h.upper
      rw [pow_succ] at ha
      have hb := h.other
      have hc : ((A ∪ B).erase x).card ≤ 6 * 2 ^ k := by omega
      have hc' : (((A ∪ B).erase x).card : ℝ) ≤ 6 * (2 : ℝ)^k := by exact_mod_cast hc
      unfold rate
      field_simp
      linarith only [hc', show 0 < (2 : ℝ)^k by positivity]



private theorem negligible (n : ℕ) :
    ((n : ℝ) * n) * (31 / 32) ^ (128 * levels n) < 1 := by
  have hp : (31 / 32 : ℝ) ^ (128 * levels n) > 0 := by positivity
  have ht : (n : ℝ) < (2 : ℝ) ^ levels n := by exact_mod_cast pow_levels n
  have hsq := mul_self_lt_mul_self (Nat.cast_nonneg (α := ℝ) n) ht
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hsq hp)
  rw [pow_mul, ← mul_pow, ← mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num)

/-- Finite union bound for simultaneous success on independent draws. -/
theorem repeat_exists {β γ : Type*} [Fintype γ] (T : Finset β)
    (P : γ → ℝ) (hP : ∀ y, 0 ≤ P y) (ht : ∑ y, P y = 1)
    (hit : β → γ → Prop)
    (h : ∀ x ∈ T, 1 / 32 ≤ ∑ y, if hit x y then P y else 0)
    {n : ℕ} (hn : T.card ≤ n * n) :
    ∃ s : Fin (128 * levels n) → γ, ∀ x ∈ T, ∃ i, hit x (s i) := by
  let t := 128 * levels n
  let bad := fun x y => if hit x y then 0 else P y
  have hb (x : β) (y : γ) : 0 ≤ bad x y := by
    unfold bad
    split
    · exact le_rfl
    · exact hP _
  have hm (x : β) (hx : x ∈ T) : (∑ y, bad x y) ≤ 31 / 32 := by
    have he : (∑ y, bad x y) + (∑ y, if hit x y then P y else 0) = 1 := by
      rw [← sum_add_distrib, ← ht]
      exact sum_congr rfl fun y _ => by unfold bad; split <;> simp
    linarith only [h x hx, he]
  have he : (∑ s : Fin t → γ, ∏ i, P (s i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin t) y => P y)]
    simp [ht]
  by_contra! hn'
  have hj : (1 : ℝ) ≤ (T.card : ℝ) * (31 / 32)^t := by
    rw [← he]
    calc
      _ ≤ ∑ s : Fin t → γ, ∑ x ∈ T, ∏ i, bad x (s i) := by
        refine sum_le_sum fun s _ => ?_
        obtain ⟨x, hx, hmiss⟩ := hn' s
        refine le_trans ?_ (single_le_sum (s := T) (f := fun x => ∏ i, bad x (s i))
          (fun x _ => prod_nonneg fun i _ => hb x (s i)) hx)
        exact le_of_eq (prod_congr rfl fun i _ => (ite_eq_right (hmiss i)).symm)
      _ ≤ ∑ _ ∈ T, (31 / 32 : ℝ)^t := by
        rw [sum_comm]
        refine sum_le_sum fun x hx => ?_
        rw [← Fintype.prod_sum (fun (_ : Fin t) y => bad x y), prod_const, card_univ,
          Fintype.card_fin]
        exact pow_le_pow_left₀ (sum_nonneg fun y _ => hb x y) (hm x hx) t
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hc : (T.card : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast hn
  exact (negligible n).not_ge (hj.trans (mul_le_mul_of_nonneg_right hc (by positivity)))

/-- One public list of dyadic trials for any family of disjoint tests. -/
theorem hit_list (T : Finset (α × α)) (A B : α × α → Finset α)
    (h : ∀ u ∈ T, ∃ k : Fin (levels (Fintype.card α)), Fits k (A u) (B u)) :
    ∃ s : Slot (Fintype.card α) → α → Bool, ∀ u ∈ T, ∃ t, success (A u) (B u) (s t) := by
  let n := Fintype.card α
  have hc : T.card ≤ n * n := (card_le_univ T).trans_eq (Fintype.card_prod _ _)
  have hs (k : Fin (levels n)) :
      ∃ v : Fin (128 * levels n) → α → Bool,
        ∀ u ∈ T, Fits k (A u) (B u) → ∃ i, success (A u) (B u) (v i) := by
    obtain ⟨hp, hp'⟩ := rate_bounds k
    obtain ⟨v, hv⟩ := repeat_exists (T.filter fun u => Fits k (A u) (B u))
      (draw (α := α) (rate k)) (draw_nonneg hp.le hp') (draw_total _)
      (fun u => success (A u) (B u)) (fun _ hu => single_hit (mem_filter.mp hu).2)
      ((card_filter_le _ _).trans hc)
    exact ⟨v, fun u hu hfit => hv u (mem_filter.mpr ⟨hu, hfit⟩)⟩
  choose v hv using hs
  refine ⟨fun t => v t.1 t.2, ?_⟩
  intro u hu
  obtain ⟨k, hk⟩ := h u hu
  obtain ⟨i, hi⟩ := hv k u hu hk
  exact ⟨(k, i), hi⟩

end Selection
end
end SFM.Sparse
