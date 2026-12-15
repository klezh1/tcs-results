module
public import SFM.EpochCountsPadding

/-!
# Binary counters for growing supports

An entire cell becomes available as soon as it belongs to the support.
Label it by its order of activation. Simultaneous activations receive
the same last rank, with vacant ranks filled by empty cells. The binary
counter groups these ranks into dyadic blocks. One live block per level
suffices, and each supported label is installed at most once per level.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset
open scoped Classical
noncomputable section

/-- Every rank in a populated prefix lies in a completed block
corresponding to a nonzero bit of the length. -/
theorem prefix_block {m c a : ℕ} (hc : c < 2^m) (ha : a < c) :
    ∃ k : Fin m, c / 2^k.val % 2 = 1 ∧ a / 2^k.val + 1 = c / 2^k.val := by
  induction m generalizing c a with
  | zero => rw [pow_zero] at hc; omega
  | succ m ih =>
    by_cases h : a / 2 < c / 2
    · rw [pow_succ] at hc
      obtain ⟨k, hk⟩ := ih (by omega) h
      exact ⟨k.succ, by simpa only [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] using hk⟩
    · exact ⟨0, by simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega⟩

theorem block_before {a c k : ℕ} (he : a / 2^k + 1 = c / 2^k) : a < c := by
  by_contra! h
  have hh := Nat.div_le_div_right (c := 2^k) h
  omega

variable {α : Type*} [Fintype α]

/-- Number of dyadic levels, also sufficient for the padded partition
passes. -/
def height (α : Type*) [Fintype α] := Nat.clog 2 (Fintype.card α) + 1

theorem height_pos (α : Type*) [Fintype α] : 0 < height α := Nat.succ_pos _

theorem height_bound (α : Type*) [Fintype α] : Fintype.card α < 2 ^ height α :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

structure Counter (α : Type*) where
  support : ℕ → Finset α
  grows : Monotone support
  owner : α → α

namespace Counter
variable (C : Counter α)

def active (t : ℕ) :=
  univ.filter (fun i => ∀ j, C.owner j = C.owner i → j ∈ C.support t)

theorem subset (t : ℕ) : C.active t ⊆ C.support t :=
  fun i hi => (mem_filter.mp hi).2 i rfl

theorem active_mono : Monotone C.active := by
  intro t u htu i hi
  exact mem_filter.mpr ⟨mem_univ _, fun j hj => C.grows htu ((mem_filter.mp hi).2 j hj)⟩

theorem active_same {i j : α} (he : C.owner i = C.owner j) (t : ℕ) :
    i ∈ C.active t ↔ j ∈ C.active t := by simp only [active, mem_filter, mem_univ, he]

def rankOf (P : ℕ → Prop) :=
  if h : ∃ t, P t then (C.active (Nat.find h)).card - 1
  else Fintype.card α

def rank (i : α) := C.rankOf (fun t => i ∈ C.active t)

theorem rank_same {i j : α} (he : C.owner i = C.owner j) : C.rank i = C.rank j := by
  have h : (fun t => i ∈ C.active t) = fun t => j ∈ C.active t :=
    funext (fun t => propext (C.active_same he t))
  exact congrArg C.rankOf h

theorem rankOf_lt (t : ℕ) (i : α) (P : ℕ → Prop) (heq : ∀ u, P u ↔ i ∈ C.active u) :
    C.rankOf P < (C.active t).card ↔ i ∈ C.active t := by
  unfold rankOf
  split
  · next h =>
    have he := (heq _).mp (Nat.find_spec h)
    have hp : 0 < (C.active (Nat.find h)).card := card_pos.mpr ⟨_, he⟩
    constructor
    · intro hlt
      by_contra hn
      have ht : t < Nat.find h := lt_of_not_ge (fun h => hn (C.active_mono h he))
      have hsub : C.active t ⊂ C.active (Nat.find h) :=
        ⟨C.active_mono ht.le, fun h => hn (h he)⟩
      have hcard := card_lt_card hsub
      omega
    · intro hi
      have hcard := card_le_card (C.active_mono (Nat.find_min' h ((heq t).mpr hi)))
      omega
  · next h =>
    exact iff_of_false (not_lt_of_ge (card_le_univ _)) (fun hi => h ⟨t,(heq t).mpr hi⟩)

theorem rank_lt (t : ℕ) (i : α) : C.rank i < (C.active t).card ↔ i ∈ C.active t :=
  C.rankOf_lt t i _ (fun _ => Iff.rfl)

def bundle (t : ℕ) (k : Fin (height α)) :=
  univ.filter fun i => (C.active t).card / 2^k.val % 2 = 1 ∧
    C.rank i / 2^k.val + 1 = (C.active t).card / 2^k.val

theorem inside (t : ℕ) (k : Fin (height α)) : C.bundle t k ⊆ C.support t := by
  intro i hi
  exact C.subset t ((C.rank_lt t i).mp (block_before (mem_filter.mp hi).2.2))

/-- Each fully eligible cell lies in one active bundle in its entirety. -/
theorem locate {i : α} {t : ℕ} (hi : ∀ j, C.owner j = C.owner i → j ∈ C.support t) :
    ∃ k, ∀ j, C.owner j = C.owner i → j ∈ C.bundle t k := by
  obtain ⟨k, hk⟩ := prefix_block
    ((card_le_univ (C.active t)).trans_lt (height_bound α))
    ((C.rank_lt t i).mpr (mem_filter.mpr ⟨mem_univ _, hi⟩))
  exact ⟨k, fun j hj => mem_filter.mpr
    ⟨mem_univ _, hk.1, by rw [C.rank_same hj]; exact hk.2⟩⟩

/-- At one block size, a label uniquely determines the whole bundle
containing it, even at visits separated by other observations. -/
theorem agree {i : α} {t u : ℕ} {k : Fin (height α)}
    (ht : i ∈ C.bundle t k) (hu : i ∈ C.bundle u k) :
    C.bundle t k = C.bundle u k := by
  have h := (mem_filter.mp ht).2.2.symm.trans (mem_filter.mp hu).2.2
  simp only [bundle, h]

theorem persists {i : α} {t u v : ℕ} {k : Fin (height α)}
    (ht : i ∈ C.bundle t k) (hv : i ∈ C.bundle v k) (htu : t ≤ u) (huv : u ≤ v) :
    C.bundle u k = C.bundle t k := by
  have h₁ := Nat.div_le_div_right (c := 2^k.val) (card_le_card (C.active_mono htu))
  have h₂ := Nat.div_le_div_right (c := 2^k.val) (card_le_card (C.active_mono huv))
  have he := (mem_filter.mp ht).2.2.symm.trans (mem_filter.mp hv).2.2
  have h := le_antisymm (h₂.trans_eq he.symm) h₁
  simp only [bundle, h]

def installed (t : ℕ) (k : Fin (height α)) :=
  (range (t+1)).image fun u => C.bundle u k

theorem per_level (t : ℕ) (k : Fin (height α)) :
    ∑ F ∈ C.installed t k, F.card ≤ (C.support t).card := by
  have hsep : (C.installed t k : Set (Finset α)).PairwiseDisjoint (fun s => s) := by
    intro F hF G hG hne
    obtain ⟨u, _, rfl⟩ := mem_image.mp hF
    obtain ⟨v, _, rfl⟩ := mem_image.mp hG
    exact disjoint_left.mpr fun _ hi hj => hne (C.agree hi hj)
  rw [← card_biUnion hsep]
  apply card_le_card
  intro i hi
  obtain ⟨F, hF, hi⟩ := mem_biUnion.mp hi
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hF
  exact C.grows (Nat.le_of_lt_succ (mem_range.mp hu)) (C.inside u k hi)

theorem total (t : ℕ) :
    ∑ k, ∑ F ∈ C.installed t k, F.card ≤ height α * (C.support t).card := by
  refine (sum_le_sum fun k _ => C.per_level t k).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Counter
end
end SFM.EpochCounts
