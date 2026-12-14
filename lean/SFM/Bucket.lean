module

public import SFM.Greedy
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity

/-!
# Isolating a price in a uniformly random bucket

The price of a label depends on the entire assignment. Fixing one label's
bucket at the two extremes brackets every other price. Averaging over a
fresh bucket for that label is a permutation of the finite product space.
No independence between a price and its own bucket is required.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SignBase Greedy

noncomputable section

variable {α β γ Ω : Type*}

/-- Uniform expectation on a finite set of outcomes. -/
def avg [Fintype Ω] (u : Ω → ℝ) : ℝ := (∑ ω, u ω) / Fintype.card Ω

theorem avg_const [Fintype Ω] [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have h : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ h.ne']

theorem avg_mono [Fintype Ω] {u v : Ω → ℝ} (h : ∀ ω, u ω ≤ v ω) : avg u ≤ avg v :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

theorem avg_nonneg [Fintype Ω] {u : Ω → ℝ} (h : ∀ ω, 0 ≤ u ω) : 0 ≤ avg u :=
  div_nonneg (sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

theorem avg_mul [Fintype Ω] (u : Ω → ℝ) (c : ℝ) :
    avg (fun ω => u ω * c) = avg u * c := by
  rw [avg, avg, ← sum_mul, div_mul_eq_mul_div]

theorem avg_sub [Fintype Ω] (u v : Ω → ℝ) :
    avg (fun ω => u ω - v ω) = avg u - avg v := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]

theorem avg_add [Fintype Ω] (u v : Ω → ℝ) :
    avg (fun ω => u ω + v ω) = avg u + avg v := by
  rw [avg, avg, avg, sum_add_distrib, add_div]

theorem avg_sum [Fintype Ω] (S : Finset α) (u : Ω → α → ℝ) :
    avg (fun ω => ∑ i ∈ S, u ω i) = ∑ i ∈ S, avg (fun ω => u ω i) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem rank_marginal_le [Fintype α] [DecidableEq α] [LinearOrder β] [LinearOrder γ]
    {f : Finset α → ℝ} (hf : IsSubmodular f) {r : α ↪ β} {s : α ↪ γ} {i : α}
    (h : ∀ j, s j < s i → r j < r i) :
    greedyOn r f univ i ≤ greedyOn s f univ i := by
  let A := univ.filter fun j => s j < s i
  let B := univ.filter fun j => r j < r i
  have hAB : A ⊆ B := fun j hj => mem_filter.mpr ⟨mem_univ _, h j (mem_filter.mp hj).2⟩
  have hi : i ∉ B := fun hmem => lt_irrefl _ (mem_filter.mp hmem).2
  have hs := hf (insert i A) B
  rw [insert_union, union_eq_right.mpr hAB, insert_inter_of_notMem hi,
    inter_eq_left.mpr hAB] at hs
  exact sub_le_sub_iff.mpr hs

/-- Lexicographic rank with a fixed tie rule. -/
def refineRank (r : α ↪ ℕ) (B : α → β) : α ↪ β ×ₗ ℕ :=
  ⟨fun i => toLex (B i, r i), fun _ _ e =>
    r.injective (congrArg Prod.snd (toLex.injective e))⟩

theorem refineRank_lt [LinearOrder β] {r : α ↪ ℕ} {B : α → β} {i j : α} :
    refineRank r B i < refineRank r B j ↔ B i < B j ∨ B i = B j ∧ r i < r j :=
  Prod.Lex.toLex_lt_toLex

section Prices

variable [Fintype α] [DecidableEq α]

/-- A width upper bound and the reference base of a normalized minor. -/
structure Valid (f : Finset α → ℝ) (y : α → ℝ) (D : ℝ) : Prop where
  submod : IsSubmodular f
  normalized : f ∅ = 0
  base : IsBase f y
  width : ∀ A, f A + f Aᶜ - f univ ≤ D

variable {f : Finset α → ℝ} {y : α → ℝ} {D : ℝ}

/-- The paper's reference bound on the absolute mass of any greedy vector. -/
def budget (y : α → ℝ) (D : ℝ) : ℝ := (∑ i, |y i|) + 2 * D

theorem Valid.width_nonneg (h : Valid f y D) : 0 ≤ D := by
  simpa [h.normalized] using h.width ∅

theorem Valid.budget_nonneg (h : Valid f y D) : 0 ≤ budget y D :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg zero_le_two h.width_nonneg)

/-- Pairwise distance of two bases is bounded by twice the maximum cut width. -/
theorem Valid.distance (h : Valid f y D) {u v : α → ℝ} (hu : IsBase f u) (hv : IsBase f v) :
    (∑ i, |u i - v i|) ≤ 2 * D := by
  let A := univ.filter fun i => v i ≤ u i
  have ha : (∑ i ∈ A, |u i - v i|) = (∑ i ∈ A, u i) - ∑ i ∈ A, v i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hi).2)
  have hb : (∑ i ∈ Aᶜ, |u i - v i|) = (∑ i ∈ Aᶜ, v i) - ∑ i ∈ Aᶜ, u i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hle : u i ≤ v i := le_of_not_ge fun he =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, he⟩)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [← sum_add_sum_compl A, ha, hb]
  linarith only [sum_add_sum_compl A u, sum_add_sum_compl A v, hu.1 A, hv.1 Aᶜ, hu.2, hv.2,
    h.width A]

theorem Valid.norm_le (h : Valid f y D) {u : α → ℝ} (hu : IsBase f u) :
    ∑ i, |u i| ≤ budget y D := by
  have ht := sum_le_sum (s := univ) (fun i _ => abs_sub_abs_le_abs_sub (u i) (y i))
  rw [sum_sub_distrib] at ht
  unfold budget
  linarith only [ht, h.distance hu h.base]

variable {m : ℕ}

/-- Prices in bucket order, with the fixed index resolving ties. -/
def prices (r : α ↪ ℕ) (f : Finset α → ℝ) (B : α → Fin m) : α → ℝ :=
  greedyOn (refineRank r B) f univ

theorem Valid.prices_base (h : Valid f y D) (r : α ↪ ℕ) (B : α → Fin m) :
    IsBase f (prices r f B) := isBase_greedyOn _ h.submod h.normalized

/-- Moving label `i` later can only increase the marginal of another label. -/
theorem prices_mono (hf : IsSubmodular f) (r : α ↪ ℕ) (B : α → Fin m)
    {i j : α} (hji : j ≠ i) {a b : Fin m} (hab : a ≤ b) :
    prices r f (Function.update B i a) j ≤ prices r f (Function.update B i b) j := by
  apply rank_marginal_le hf
  intro k hk
  rw [refineRank_lt, Function.update_of_ne hji] at hk ⊢
  by_cases hki : k = i
  · subst k
    rw [Function.update_self] at hk ⊢
    rcases hk with hlt | ⟨he, hr⟩
    · exact .inl (hab.trans_lt hlt)
    · rcases hab.eq_or_lt with e | lt
      · exact .inr ⟨e.trans he, hr⟩
      · exact .inl (lt.trans_eq he)
  · rw [Function.update_of_ne hki] at hk ⊢
    exact hk

/-- Absolute mass sharing the queried label's bucket, excluding that label. -/
def other (v : α → ℝ) (B : α → Fin m) (i : α) : ℝ :=
  ∑ j ∈ univ.erase i, if B j = B i then |v j| else 0

theorem other_nonneg (v : α → ℝ) (B : α → Fin m) (i : α) : 0 ≤ other v B i :=
  sum_nonneg fun _ _ => by split <;> simp

variable [NeZero m]

theorem Valid.other_resampled (h : Valid f y D) (r : α ↪ ℕ) (i : α) (B : α → Fin m) :
    (∑ k : Fin m, other (prices r f (Function.update B i k)) (Function.update B i k) i) ≤
      2 * budget y D := by
  let lo := prices r f (Function.update B i ⊥)
  let hi := prices r f (Function.update B i ⊤)
  unfold other
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ univ.erase i, (|lo j| + |hi j|) := by
      refine sum_le_sum fun j hj => ?_
      have hji := (mem_erase.mp hj).1
      simp only [Function.update_self, Function.update_of_ne hji, sum_ite_eq, mem_univ,
        ↓reduceIte]
      have h₁ : lo j ≤ prices r f (Function.update B i (B j)) j :=
        prices_mono h.submod r B hji bot_le
      have h₂ : prices r f (Function.update B i (B j)) j ≤ hi j :=
        prices_mono h.submod r B hji le_top
      exact abs_le.mpr ⟨by linarith only [h₁, neg_le_abs (lo j), abs_nonneg (hi j)],
        by linarith only [h₂, le_abs_self (hi j), abs_nonneg (lo j)]⟩
    _ ≤ ∑ j, (|lo j| + |hi j|) :=
      sum_le_univ_sum_of_nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib, two_mul]
      exact add_le_add (h.norm_le (h.prices_base r _)) (h.norm_le (h.prices_base r _))

/-- Equation `pilot:bucket` on the full finite space of independent assignments. -/
theorem Valid.other_bound (h : Valid f y D) (r : α ↪ ℕ) (i : α) :
    avg (fun B : α → Fin m => other (prices r f B) B i) ≤ 2 * budget y D / m := by
  let g (B : α → Fin m) := other (prices r f B) B i
  let swap := fun z : (α → Fin m) × Fin m => (Function.update z.1 i z.2, z.1 i)
  have hinv : Function.Involutive swap := by
    intro z
    simp [swap]
  have he := Fintype.sum_equiv hinv.toPerm (fun z => g (swap z).1) (fun z => g z.1)
    (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [swap, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at he
  have hs := sum_le_sum (s := univ) fun B _ => h.other_resampled (m := m) r i B
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  have hc : 0 < (Fintype.card (α → Fin m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [avg, div_le_iff₀' hc, ← mul_div_assoc, le_div_iff₀' hm]
  exact he.symm.trans_le hs

end Prices

end

end SFM.Bucket
