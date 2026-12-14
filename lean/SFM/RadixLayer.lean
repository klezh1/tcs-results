module

public import SFM.Layers
public import Mathlib.Order.Prod.Lex.Basic

/-!
# One radix layer of a stable merge

In a common high-bit bucket, the old order first compares the source
bit and the new order first compares the target bit. The two extreme
classes remain in place. The two middle classes exchange positions,
preserving the order within each class. All exchanged pairs are therefore
in target order afterwards.
-/

@[expose] public section

namespace SFM.Radix

open Finset Intervals Layers

abbrev Key := ℕ ×ₗ ℕ
abbrev Rank := ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))

variable {α : Type*} [Fintype α]
    (s p : α ≃ Fin (Fintype.card α)) (q r : ℕ)

/-- The common high source and target digits of a single exchange. -/
def key (i : α) : Key :=
  toLex ((s i).val / 2 ^ (q+1), (p i).val / 2 ^ (r+1))

/-- Refine the high source block by a target bucket, then a source
half-block, then the full target rank. -/
def state : α ↪ Rank where
  toFun i := toLex ((s i).val / 2 ^ (q+1), toLex ((p i).val / 2 ^ r,
    toLex ((s i).val / 2 ^ q, (p i).val)))
  inj' := by
    intro i j h
    apply p.injective
    apply Fin.ext
    exact congrArg Prod.snd (toLex.injective
      (congrArg Prod.snd (toLex.injective (congrArg Prod.snd (toLex.injective h)))))

theorem state_lt (i j : α) :
    state s p q r i < state s p q r j ↔
    (s i).val / 2 ^ (q+1) < (s j).val / 2 ^ (q+1) ∨
      (s i).val / 2 ^ (q+1) = (s j).val / 2 ^ (q+1) ∧
        ((p i).val / 2 ^ r < (p j).val / 2 ^ r ∨
          (p i).val / 2 ^ r = (p j).val / 2 ^ r ∧
            ((s i).val / 2 ^ q < (s j).val / 2 ^ q ∨
              (s i).val / 2 ^ q = (s j).val / 2 ^ q ∧ (p i).val < (p j).val)) := by
  simp only [state, Function.Embedding.coeFn_mk, Prod.Lex.toLex_lt_toLex]

def digit (s : α ≃ Fin (Fintype.card α)) (q : ℕ) (i : α) : ℕ :=
  (s i).val / 2 ^ q % 2

private theorem small (i : α) : digit s q i < 2 :=
  Nat.mod_lt _ (by decide)

private theorem promote {i j : α}
    (h : (s i).val / 2 ^ (q+1) < (s j).val / 2 ^ (q+1)) :
    (s i).val / 2 ^ q < (s j).val / 2 ^ q := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
  omega

private theorem compare_digits {i j : α}
    (h : (s i).val / 2 ^ (q+1) = (s j).val / 2 ^ (q+1)) :
    ((s i).val / 2 ^ q < (s j).val / 2 ^ q ↔ digit s q i < digit s q j) ∧
    ((s i).val / 2 ^ q = (s j).val / 2 ^ q ↔ digit s q i = digit s q j) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
  unfold digit
  omega

private theorem key_components {i j : α} (h : key s p q r i = key s p q r j) :
    (s i).val / 2 ^ (q+1) = (s j).val / 2 ^ (q+1) ∧
    (p i).val / 2 ^ (r+1) = (p j).val / 2 ^ (r+1) :=
  Prod.mk.inj (toLex.injective h)

private theorem target_digit {i j : α} (h : key s p q r i = key s p q r j)
    (hd : digit p r i < digit p r j) : (p i).val < (p j).val := by
  have hdiv := (compare_digits p r (key_components s p q r h).2).1.mpr hd
  exact lt_of_not_ge fun he => hdiv.not_ge (Nat.div_le_div_right he)

private theorem earlier_before {i j : α} (h : key s p q r i < key s p q r j) :
    state s p q (r+1) i < state s p q (r+1) j := by
  rw [state_lt]
  rcases Prod.Lex.toLex_lt_toLex.mp h with hs | ⟨hs,hp⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hs, Or.inl hp⟩

private theorem earlier_after {i j : α} (h : key s p q r i < key s p q r j) :
    state s p q r i < state s p q r j := by
  rw [state_lt]
  rcases Prod.Lex.toLex_lt_toLex.mp h with hs | ⟨hs,hp⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hs, Or.inl (promote p r hp)⟩

private theorem inside_before {i j : α} (h : key s p q r i = key s p q r j) :
    state s p q (r+1) i < state s p q (r+1) j ↔
      digit s q i < digit s q j ∨ digit s q i = digit s q j ∧ (p i).val < (p j).val := by
  obtain ⟨hs,hp⟩ := key_components s p q r h
  obtain ⟨h₁,h₂⟩ := compare_digits s q hs
  simp only [state_lt, hs, hp, lt_self_iff_false, true_and, false_or, h₁, h₂]

private theorem inside_after {i j : α} (h : key s p q r i = key s p q r j) :
    state s p q r i < state s p q r j ↔
      digit p r i < digit p r j ∨ digit p r i = digit p r j ∧
        (digit s q i < digit s q j ∨ digit s q i = digit s q j ∧ (p i).val < (p j).val) := by
  obtain ⟨hs,hp⟩ := key_components s p q r h
  obtain ⟨h₁,h₂⟩ := compare_digits s q hs
  obtain ⟨h₃,h₄⟩ := compare_digits p r hp
  simp only [state_lt, hs, lt_self_iff_false, true_and, false_or, h₁, h₂, h₃, h₄]

/-- Exactly the pairs of middle classes change order. -/
theorem reversal_iff (i j : α) :
    (state s p q (r+1) j < state s p q (r+1) i ∧ state s p q r i < state s p q r j) ↔
      key s p q r i = key s p q r j ∧
      digit s q i = 1 ∧ digit p r i = 0 ∧ digit s q j = 0 ∧ digit p r j = 1 := by
  by_cases hk : key s p q r i = key s p q r j
  · rw [inside_before s p q r hk.symm, inside_after s p q r hk, and_iff_right hk]
    have h₁ := small s q i
    have h₂ := small s q j
    have h₃ := small p r i
    have h₄ := small p r j
    have h₅ := target_digit s p q r hk
    omega
  · refine iff_of_false ?_ (fun h => hk h.1)
    intro h
    rcases lt_or_gt_of_ne hk with h' | h'
    · exact h.1.not_ge (earlier_before s p q r h').le
    · exact h.2.not_ge (earlier_after s p q r h').le

theorem reversed (i j : α)
    (h₁ : state s p q (r+1) j < state s p q (r+1) i)
    (h₂ : state s p q r i < state s p q r j) : p i < p j := by
  obtain ⟨hk, _, hi, _, hj⟩ := (reversal_iff s p q r i j).mp ⟨h₁,h₂⟩
  exact target_digit s p q r hk (by rw [hi, hj]; decide)

/-- One occupied key for each pair of high-digit buckets. -/
def A : Finset Key := univ.image (key s p q r)

/-- A coarse class number, unchanged by the exchange. A value of one
means that the label belongs to one of the two middle classes. -/
def level (i : α) : ℕ := digit s q i + digit p r i

def P (k : Key) : Finset α :=
  univ.filter fun i => key s p q r i < k ∨ key s p q r i = k ∧ level s p q r i = 0

abbrev Part (k : Key) := {i : α // key s p q r i = k ∧ level s p q r i = 1}

def e (k : Key) : Part s p q r k ↪ α := ⟨Subtype.val, Subtype.val_injective⟩

def B (k : Key) : Finset (Part s p q r k) :=
  univ.filter fun i => digit s q i.val = 1

theorem mem_P (k : Key) (i : α) :
    i ∈ P s p q r k ↔ key s p q r i < k ∨ key s p q r i = k ∧ level s p q r i = 0 := by
  simp [P]

theorem mem_part (k : Key) (i : α) :
    i ∈ univ.map (e s p q r k) ↔ key s p q r i = k ∧ level s p q r i = 1 := by
  constructor
  · intro hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact j.property
  · intro h
    exact mem_map.mpr ⟨⟨i,h⟩, mem_univ _, rfl⟩

/-- The promoted group in the middle interval has source bit one. -/
theorem swap (k : Key) (_ : k ∈ A s p q r) :
    BlockSwap (state s p q (r+1)) (state s p q r) (e s p q r) k (B s p q r k) := by
  intro i j
  have hi := i.property.2
  have hj := j.property.2
  unfold level at hi hj
  have hk := i.property.1.trans j.property.1.symm
  simp only [reversal_iff, e, Function.Embedding.coeFn_mk, hk, true_and,
    B, mem_filter, mem_univ]
  omega

variable [DecidableEq α]

theorem mem_end (k : Key) (i : α) :
    i ∈ P s p q r k ∪ univ.map (e s p q r k) ↔
      key s p q r i < k ∨ key s p q r i = k ∧ level s p q r i ≤ 1 := by
  rw [mem_union, mem_P, mem_part, or_assoc, ← and_or_left]
  have hn : level s p q r i = 0 ∨ level s p q r i = 1 ↔ level s p q r i ≤ 1 := by omega
  rw [hn]

theorem chain : Intervals.Chain (P s p q r) (e s p q r) := by
  constructor
  · intro k
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨hk,hl⟩ := (mem_part s p q r k i).mp hi'
    simp [mem_P, hk, hl] at hi
  · intro k l hkl i hi
    apply (mem_P _ _ _ _ _ _).mpr
    left
    rcases (mem_end s p q r k i).mp hi with h | ⟨h,_⟩
    · exact h.trans hkl
    · exact h.trans_lt hkl

private theorem ordered (R : α ↪ Rank)
    (hk : ∀ {i j}, key s p q r i < key s p q r j → R i < R j)
    (hl : ∀ {i j}, key s p q r i = key s p q r j → R i < R j →
      level s p q r i ≤ level s p q r j) :
    Consecutive R (P s p q r) (e s p q r) := by
  intro k
  have hcut (x : ℕ) (i j : α) (hji : R j < R i)
      (hi : key s p q r i < k ∨ key s p q r i = k ∧ level s p q r i ≤ x) :
      key s p q r j < k ∨ key s p q r j = k ∧ level s p q r j ≤ x := by
    have hle : key s p q r j ≤ key s p q r i :=
      le_of_not_gt fun h => hji.not_ge (hk h).le
    rcases hi with h | ⟨h, hx⟩
    · exact Or.inl (hle.trans_lt h)
    rcases hle.eq_or_lt with h' | h'
    · exact Or.inr ⟨h'.trans h, (hl h' hji).trans hx⟩
    · exact Or.inl (h'.trans_eq h)
  constructor
  · intro i hi j hji
    rw [mem_P] at hi ⊢
    simpa only [Nat.le_zero] using hcut 0 i j hji (by simpa only [Nat.le_zero] using hi)
  · intro i hi j hji
    rw [mem_end] at hi ⊢
    exact hcut 1 i j hji hi

theorem before :
    Consecutive (state s p q (r+1)) (P s p q r) (e s p q r) := by
  apply ordered s p q r _ (earlier_before s p q r)
  intro i j hk h
  rw [inside_before s p q r hk] at h
  have h₁ := small p r i
  have h₂ := target_digit s p q r hk.symm
  unfold level
  omega

theorem after :
    Consecutive (state s p q r) (P s p q r) (e s p q r) := by
  apply ordered s p q r _ (earlier_after s p q r)
  intro i j hk h
  rw [inside_after s p q r hk] at h
  have h₁ := small s q i
  unfold level
  omega

/-- No label outside the union of middle intervals changes any comparison. -/
theorem fixed (i : α) (hi : i ∉ (A s p q r).biUnion (fun k => univ.map (e s p q r k)))
    (j : α) :
    state s p q (r+1) j < state s p q (r+1) i ↔ state s p q r j < state s p q r i := by
  have hn : level s p q r i ≠ 1 := by
    intro h
    exact hi (mem_biUnion.mpr ⟨key s p q r i, mem_image_of_mem _ (mem_univ i),
      (mem_part _ _ _ _ _ _).mpr ⟨rfl,h⟩⟩)
  constructor
  · intro h
    refine lt_of_le_of_ne (le_of_not_gt fun h' => ?_) ?_
    · obtain ⟨_,hs,hp,_⟩ := (reversal_iff s p q r i j).mp ⟨h,h'⟩
      exact hn (by simp [level, hs, hp])
    · exact fun he => h.ne (congrArg _ ((state s p q r).injective he))
  · intro h
    refine lt_of_le_of_ne (le_of_not_gt fun h' => ?_) ?_
    · obtain ⟨_,_,_,hs,hp⟩ := (reversal_iff s p q r j i).mp ⟨h',h⟩
      exact hn (by simp [level, hs, hp])
    · exact fun he => h.ne (congrArg _ ((state s p q (r+1)).injective he))

end SFM.Radix
