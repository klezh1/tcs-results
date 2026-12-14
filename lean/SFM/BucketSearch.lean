module

public import SFM.Bucket

/-!
# Binary search within a bucket

A dyadic split is made on the fixed tie ranks. Each interval has its exact
sum from two prefixes. When a label dominates the other mass in its bucket,
the larger absolute sum follows that label all the way to its unique leaf.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SignBase Greedy

noncomputable section

variable {α : Type*} [Fintype α] {m : ℕ}

def group (B : α → Fin m) (k : Fin m) : Finset α :=
  univ.filter fun i => B i = k

@[simp] theorem mem_group {B : α → Fin m} {k : Fin m} {i : α} :
    i ∈ group B k ↔ B i = k := by simp [group]

def block (r : α ↪ ℕ) (B : α → Fin m) (k : Fin m) (a z : ℕ) : Finset α :=
  univ.filter fun i => B i = k ∧ a ≤ r i ∧ r i < z

@[simp] theorem mem_block {r : α ↪ ℕ} {B : α → Fin m} {k : Fin m} {a z : ℕ} {i : α} :
    i ∈ block r B k a z ↔ B i = k ∧ a ≤ r i ∧ r i < z := by simp [block]

def initial (r : α ↪ ℕ) (B : α → Fin m) (k : Fin m) (a : ℕ) : Finset α :=
  univ.filter fun i => refineRank r B i < toLex (k, a)

/-- Two oracle values at the endpoints of the rank interval. -/
def readBlock (r : α ↪ ℕ) (f : Finset α → ℝ) (B : α → Fin m) (k : Fin m) (a z : ℕ) : ℝ :=
  f (initial r B k z) - f (initial r B k a)

variable [DecidableEq α]

theorem readBlock_eq (r : α ↪ ℕ) (f : Finset α → ℝ) (B : α → Fin m)
    (k : Fin m) {a z : ℕ} (h : a ≤ z) :
    readBlock r f B k a z = ∑ i ∈ block r B k a z, prices r f B i := by
  have hp (t : ℕ) : ∑ i ∈ initial r B k t, prices r f B i = f (initial r B k t) - f ∅ :=
    greedyOn_prefix _ _ fun _ hi _ hj =>
      mem_filter.mpr ⟨mem_univ _, hj.trans (mem_filter.mp hi).2⟩
  have hs : initial r B k a ⊆ initial r B k z := by
    intro i hi
    have hle : toLex (k, a) ≤ toLex (k, z) := by
      rcases h.eq_or_lt with rfl | hlt
      · exact le_rfl
      · apply le_of_lt
        rw [Prod.Lex.toLex_lt_toLex]
        exact .inr ⟨rfl, hlt⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le hle⟩
  have he : block r B k a z = initial r B k z \ initial r B k a := by
    ext i
    have hini (t) : i ∈ initial r B k t ↔ B i < k ∨ B i = k ∧ r i < t := by
      simp only [initial, mem_filter, mem_univ, true_and]
      exact Prod.Lex.toLex_lt_toLex (x := (B i, r i)) (y := (k, t))
    rw [mem_block, mem_sdiff, hini, hini]
    by_cases hlt : B i < k
    · simp [hlt, hlt.ne]
    · by_cases heq : B i = k <;> simp [hlt, heq, and_comm]
  rw [he, sum_sdiff_eq_sub hs, hp, hp, readBlock]
  ring

/-- A limit of `d` halvings suffices for all tie ranks in the interval. -/
def locate (r : α ↪ ℕ) (f : Finset α → ℝ) (B : α → Fin m) (k : Fin m) :
    ℕ → ℕ → Option α
  | 0, a =>
    if h : (block r B k a (a + 1)).Nonempty then some h.choose else none
  | d + 1, a =>
    if |readBlock r f B k a (a + 2 ^ d)| ≥
        |readBlock r f B k (a + 2 ^ d) (a + 2 ^ (d + 1))|
    then locate r f B k d a else locate r f B k d (a + 2 ^ d)

omit [DecidableEq α] in
theorem locate_bucket {r : α ↪ ℕ} {f : Finset α → ℝ} {B : α → Fin m}
    {k : Fin m} {d a : ℕ} {i : α} (h : locate r f B k d a = some i) : B i = k := by
  induction d generalizing a with
  | zero =>
    rw [locate] at h
    split at h
    · next hne =>
      cases h
      exact (mem_block.mp hne.choose_spec).1
    · contradiction
  | succ d ih =>
    rw [locate] at h
    split at h <;> exact ih h

theorem abs_sum_le_other {v : α → ℝ} {B : α → Fin m} {i : α} {S : Finset α}
    (hgroup : ∀ j ∈ S, B j = B i) (hmiss : i ∉ S) :
    |∑ j ∈ S, v j| ≤ other v B i := by
  unfold other
  rw [← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro j hj
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hmiss (e ▸ hj), mem_univ _⟩, hgroup j hj⟩
  · exact fun _ _ _ => abs_nonneg _

/-- A heavy coordinate cannot be cancelled by the rest of its bucket. -/
theorem isolated_sum {v y : α → ℝ} {B : α → Fin m} {i : α} {b : ℝ} {S : Finset α}
    (hy : b ≤ |y i|) (hd : |v i - y i| ≤ b / 4) (ho : other v B i ≤ b / 4)
    (hgroup : ∀ j ∈ S, B j = B i) (hi : i ∈ S) :
    b / 2 ≤ |∑ j ∈ S, v j| := by
  have hm : |∑ j ∈ S.erase i, v j| ≤ b / 4 :=
    (abs_sum_le_other (fun j hj => hgroup j (mem_of_mem_erase hj)) (notMem_erase _ _)).trans ho
  have ht := abs_sub_abs_le_abs_sub (v i) (∑ j ∈ S, v j)
  have he : v i - (∑ j ∈ S, v j) = -(∑ j ∈ S.erase i, v j) := by
    rw [← sum_erase_add S v hi]
    ring
  rw [he, abs_neg] at ht
  rw [abs_sub_comm] at hd
  linarith only [hy, hd, hm, ht, abs_sub_abs_le_abs_sub (y i) (v i)]

theorem locate_isolated {r : α ↪ ℕ} {f : Finset α → ℝ} {B : α → Fin m}
    {i : α} {y : α → ℝ} {b : ℝ} (hb : 0 < b) (hy : b ≤ |y i|)
    (hd : |prices r f B i - y i| ≤ b / 4) (ho : other (prices r f B) B i ≤ b / 4)
    {d a : ℕ} (hlo : a ≤ r i) (hhi : r i < a + 2 ^ d) :
    locate r f B (B i) d a = some i := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at hhi
    have hne : (block r B (B i) a (a + 1)).Nonempty :=
      ⟨i, mem_block.mpr ⟨rfl, hlo, hhi⟩⟩
    rw [locate, dite_eq_left hne]
    have h := (mem_block.mp hne.choose_spec).2
    exact congrArg some (r.injective (by omega))
  | succ d ih =>
    have him (l u : ℕ) (hl : l ≤ r i) (hu : r i < u) :
        b / 2 ≤ |readBlock r f B (B i) l u| := by
      rw [readBlock_eq _ _ _ _ (hl.trans hu.le)]
      exact isolated_sum hy hd ho (fun _ hj => (mem_block.mp hj).1)
        (mem_block.mpr ⟨rfl, hl, hu⟩)
    have hom (l u : ℕ) (hle : l ≤ u) (hn : ¬ (l ≤ r i ∧ r i < u)) :
        |readBlock r f B (B i) l u| ≤ b / 4 := by
      rw [readBlock_eq _ _ _ _ hle]
      exact (abs_sum_le_other (i := i) (B := B) (fun _ hj => (mem_block.mp hj).1)
        (fun h => hn (mem_block.mp h).2)).trans ho
    have he : a + 2 ^ (d + 1) = a + 2 ^ d + 2 ^ d := by ring
    rw [locate, he]
    rw [he] at hhi
    by_cases h : r i < a + 2 ^ d
    · have h₁ := him a (a + 2 ^ d) hlo h
      have h₂ := hom (a + 2 ^ d) (a + 2 ^ d + 2 ^ d) (by omega) (by omega)
      rw [ite_eq_left (by linarith only [h₁, h₂, hb])]
      exact ih hlo h
    · have h₁ := hom a (a + 2 ^ d) (by omega) (by omega)
      have h₂ := him (a + 2 ^ d) (a + 2 ^ d + 2 ^ d) (by omega) hhi
      rw [ite_eq_right (by linarith only [h₁, h₂, hb])]
      exact ih (by omega) hhi

/-- Indicator for the event whose probability is corrected by repetition. -/
def miss (r : α ↪ ℕ) (f : Finset α → ℝ) (y : α → ℝ) (d : ℕ) (b : ℝ)
    (B : α → Fin m) (i : α) : ℝ :=
  if |prices r f B i - y i| ≤ b / 4 ∧ locate r f B (B i) d 0 ≠ some i then 1 else 0

def failure (r : α ↪ ℕ) (f : Finset α → ℝ) (y : α → ℝ) (d m : ℕ) (b : ℝ) (i : α) : ℝ :=
  avg fun B : α → Fin m => miss r f y d b B i

theorem failure_nonneg (r : α ↪ ℕ) (f : Finset α → ℝ) (y : α → ℝ) (d m : ℕ)
    (b : ℝ) (i : α) : 0 ≤ failure r f y d m b i :=
  avg_nonneg fun _ => by unfold miss; split <;> simp

theorem Valid.failure_bound [NeZero m] {f : Finset α → ℝ} {y : α → ℝ} {D b : ℝ}
    (h : Valid f y D) {r : α ↪ ℕ} {d : ℕ} {i : α}
    (hr : r i < 2 ^ d) (hb : 0 < b) (hy : b ≤ |y i|) :
    failure r f y d m b i * (b / 4) ≤ 2 * budget y D / m := by
  refine le_trans ?_ (h.other_bound r i)
  rw [failure, ← avg_mul]
  apply avg_mono
  intro B
  unfold miss
  split
  · next hbad =>
    rw [one_mul]
    by_contra! hlt
    exact hbad.2 (locate_isolated hb hy hbad.1 hlt.le (Nat.zero_le _) (by simpa using hr))
  · rw [zero_mul]
    exact other_nonneg _ _ _

end

end SFM.Bucket
