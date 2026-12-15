module

public import SFM.FilterStore

/-!
# Termination of graph rechecks at fixed public data

After the first sweep, a crossing edge can retire only by entry of its
outside endpoint into the cover. Between such entries the number of
stored inside and active crossing edges increases whenever another
deletion is necessary. The bound is independent of the number of worlds.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L Ω : Type*} [Fintype L] [Fintype Ω] {n : ℕ}

def load (P : Store L n) (l : Levels n) := (P.data l).inside.length + (P.data l).outer.length
def size (P : Store L n) := ∑ l, load P l
def slots (L : Type*) [Fintype L] (n : ℕ) :=
  Fintype.card (Levels n) * (capacity L + Fintype.card L)
def rank (P : Store L n) :=
  (Fintype.card L - P.cover.card) * (slots L n + 1) + (slots L n - size P)
def steps (L : Type*) [Fintype L] (n : ℕ) := Fintype.card L * (slots L n + 1) + slots L n + 2

omit [Fintype L] in
theorem matching_length {M : List (L × L)} {V : Finset L} (hm : Crossing.Matching V M) :
    M.length ≤ V.card := by
  induction hm with
  | nil => exact Nat.zero_le _
  | @pair V i j M hi hj hne h ih =>
    rw [List.length_cons]
    have h₁ := card_le_card (erase_subset j (V.erase i))
    have h₂ := card_erase_add_one hi
    omega

theorem load_bound (P : Store L n) (l : Levels n) :
    load P l ≤ capacity L + Fintype.card L := by
  have h := Crossing.insertion_bound ((P.data l).history.mono (subset_univ _))
  have h' := matching_length (P.data l).pairing
  rw [card_univ] at h h'
  exact Nat.add_le_add h h'

theorem size_bound (P : Store L n) : size P ≤ slots L n := by
  simpa only [sum_const, card_univ, smul_eq_mul, slots, size] using
    (sum_le_sum (s := univ) (fun l _ => load_bound P l))

theorem rank_bound (P : Store L n) : rank P + 2 ≤ steps L n := by
  unfold rank steps
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.sub_le _ _)) _

variable {P : Store L n} {d : L → L → ℝ} {X : L → Ω → Bool} {s : Scale}
  {p : Law Ω} {G : Ω → Prop} (hp : Prepared X s p G P) (W : Sweep P d (g X p G))

include hp in
theorem same_held (he : W.next.cover = P.cover) (l : Levels n) :
    held (P.data l) W.next.cover (g X p G) (unit l) = (P.data l).outer := by
  rw [he, held, List.filter_eq_self]
  rintro ⟨i,j⟩ hij
  exact decide_eq_true (And.intro ((P.data l).directed i j hij).2 (hp.2 l i j hij))

include hp in
theorem sum_load (he : W.next.cover = P.cover) :
    size W.next = (∑ l, ((W.update l).inner.length + (W.update l).outer.length)) + size P := by
  rw [size, size, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  change ((W.update l).inner ++ (P.data l).inside).length +
      ((W.update l).outer ++ held (P.data l) W.next.cover (g X p G) (unit l)).length = _
  rw [same_held hp W he, List.length_append, List.length_append, load]
  omega

include hp in
theorem growth (he : W.next.cover = P.cover)
    (hne : shrinkFlag X s G W.next ≠ G) : size P < size W.next := by
  rw [sum_load hp W he]
  by_contra! hz
  have hn : (∑ l, ((W.update l).inner.length + (W.update l).outer.length)) = 0 := by omega
  apply hne
  funext x
  apply propext
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro l
  have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hn l (mem_univ l)
  have h₁ := List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right ht)
  have h₂ := List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_left ht)
  have h₃ : bill X W.next x l = bill X P x l := by
    change (Crossing.crossing _ (((W.update l).inner ++ (P.data l).inside) ++
      ((W.update l).outer ++ P.receipts l)) : ℝ) = _
    rw [h₁, h₂, List.nil_append, List.nil_append]
    rfl
  rw [h₃]
  exact hp.1 x h l

include hp in
theorem decreases (hne : shrinkFlag X s G W.next ≠ G) : rank W.next < rank P := by
  by_cases he : W.next.cover = P.cover
  · have h := growth hp W he hne
    have hh := size_bound W.next
    rw [rank, rank, he]
    omega
  · have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨W.growing, Ne.symm he⟩)
    have h₁ := card_le_univ W.next.cover
    have h₂ : Fintype.card L - W.next.cover.card + 1 ≤ Fintype.card L - P.cover.card := by omega
    have h₃ := Nat.mul_le_mul_right (slots L n + 1) h₂
    rw [Nat.add_mul, one_mul] at h₃
    unfold rank
    omega

end
end SFM.FilterSweep
