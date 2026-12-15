module

public import SFM.RepairBalance

/-!
# A complete reader of all count prefixes

There is one address for the preceding set and one for each distinct
count among interior labels. This suffices for every upper mask of the
count, including thresholds above the largest value. A single lookup
on a bin or tie therefore costs at most eight calls per signed pair
of fields, plus two calls.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset
open scoped Classical
noncomputable section

variable {α Z : Type*} [Fintype α] [Fintype Z] {Q : Type} [DecidableEq Q]

abbrev Snapshot (α Z : Type*) := α → Entry (Key (Signs Z))

def inside : Entry (Key (Signs Z)) → Bool
  | .inside _ _ => true
  | _ => false

def before : Entry (Key (Signs Z)) → Bool
  | .before => true
  | _ => false

def value : Entry (Key (Signs Z)) → ℕ
  | .inside _ k => total k
  | _ => 0

def occupiedCounts (v : Snapshot α Z) :=
  (univ.filter (fun i => inside (v i))).image (fun i => value (v i))

def precedingSet (v : Snapshot α Z) := univ.filter (fun i => before (v i))

def countPrefix (v : Snapshot α Z) (c : ℕ) :=
  univ.filter fun i => before (v i) ∨ (inside (v i) ∧ c ≤ value (v i))

def countRead (proj : Finset α → Q) : Reader α (Signs Z) Q :=
  fun _ v => insert (proj (precedingSet v)) ((occupiedCounts v).image
    (fun c => proj (countPrefix v c)))

theorem countRead_mem (proj : Finset α → Q) (v : Snapshot α Z) (b c : ℕ) :
    proj (countPrefix v c) ∈ countRead proj b v := by
  let C := (occupiedCounts v).filter (fun j => c ≤ j)
  have hm (i : α) (hi : inside (v i)) (h : c ≤ value (v i)) : value (v i) ∈ C :=
    mem_filter.mpr ⟨mem_image_of_mem (fun i => value (v i))
      (mem_filter.mpr ⟨mem_univ i, hi⟩), h⟩
  by_cases hc : C.Nonempty
  · let k := C.min' hc
    have hk : k ∈ occupiedCounts v ∧ c ≤ k := mem_filter.mp (C.min'_mem hc)
    have he : countPrefix v k = countPrefix v c := by
      ext i
      simp only [countPrefix, mem_filter, mem_univ, true_and]
      exact or_congr_right ⟨fun ⟨hi,h⟩ => ⟨hi, hk.2.trans h⟩,
        fun ⟨hi,h⟩ => ⟨hi, C.min'_le _ (hm i hi h)⟩⟩
    exact mem_insert_of_mem (mem_image.mpr ⟨k, hk.1, congrArg proj he⟩)
  have he : countPrefix v c = precedingSet v := by
    ext i
    simp only [countPrefix, precedingSet, mem_filter, mem_univ, true_and]
    exact or_iff_left (fun h => hc ⟨_, hm i h.1 h.2⟩)
  rw [he]
  exact mem_insert_self _ _

variable (s : Scores α (Signs Z))

omit [Fintype α] [Fintype Z] in
theorem inside_entry (l : Level) (b : ℕ) (S : Finset Event) (i : α) :
    inside (s.entry l b S i) ↔ s.place l S (s.pos i) = b := by
  simp only [entry]
  split_ifs <;> simp only [inside, Bool.false_eq_true, true_iff, false_iff] <;> omega

omit [Fintype α] [Fintype Z] in
theorem before_entry (l : Level) (b : ℕ) (S : Finset Event) (i : α) :
    before (s.entry l b S i) ↔ b < s.place l S (s.pos i) := by
  simp only [entry]
  split_ifs <;> simp only [before, Bool.false_eq_true, true_iff, false_iff] <;> omega

omit [Fintype α] in
theorem value_entry (l : Level) (b : ℕ) (S : Finset Event) (i : α)
    (h : s.place l S (s.pos i) = b) :
    value (s.entry l b S i) = total (s.localKey S i) := by
  simp [entry, h, value]

theorem occupied_member (l : Level) (b : ℕ) (S : Finset Event)
    {x : ℕ} (hx : x ∈ occupiedCounts (s.entry l b S)) :
    ∃ i, s.place l S (s.pos i) = b ∧ total (s.localKey S i) = x := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have he := (s.inside_entry l b S i).mp (mem_filter.mp hi).2
  exact ⟨i, he, (s.value_entry l b S i he).symm⟩

theorem counts_card (h : s.Balanced) (l : Level) (b : ℕ) (S : Finset Event) :
    (occupiedCounts (s.entry l b S)).card ≤ Fintype.card Z * 8 + 1 := by
  let T := occupiedCounts (s.entry l b S)
  rcases T.eq_empty_or_nonempty with h₀ | h₀
  · change T.card ≤ _
    simp [h₀]
  let m := T.min' h₀
  obtain ⟨j, hj, he⟩ := s.occupied_member l b S (T.min'_mem h₀)
  have hs : T ⊆ Icc m (m + Fintype.card Z * 8) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := s.occupied_member l b S hx
    refine mem_Icc.mpr ⟨T.min'_le _ hx, ?_⟩
    exact (h.total_le (hi.trans hj.symm)).trans_eq (congrArg (· + Fintype.card Z * 8) he)
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Icc]
  omega

theorem read_bound (h : s.Balanced) (proj : Finset α → Q)
    (l : Level) (b : ℕ) (S : Finset Event) :
    (countRead proj b (s.entry l b S)).card ≤ Fintype.card Z * 8 + 2 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (s.counts_card h l b S)) _)

end
end SFM.Repair.Phases.Scores
