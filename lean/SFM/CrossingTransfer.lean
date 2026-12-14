module

public import SFM.Crossing
public import SFM.Centering

/-!
# Transferring matching bounds across a changing exceptional set

At a fixed visit take a cover of the disagreeing short edges on each side.
For a maintained crossing pair, also mark the partner of a marked vertex,
and mark both ends if the pair disagrees. These marks cover short
disagreements across the partition by a two-edge path. This gives a factor
four on the two same-side matching bounds without an edge-coloring step.
-/

@[expose] public section

namespace SFM.Crossing

open Finset

variable {α : Type*} [DecidableEq α] {V : Finset α} {M : List (α × α)}

/-- A stored pair can be traversed either way. -/
def Adjacent (M : List (α × α)) (i j : α) : Prop := (i,j) ∈ M ∨ (j,i) ∈ M

/-- Realize the cardinality-indexed matching used by the centering bounds
as an explicit list. -/
theorem realize {E : α → α → Prop} {k : ℕ} (h : Centering.HasMatching E V k) :
    ∃ M, Matching V M ∧ Uses E M ∧ M.length = k := by
  induction h with
  | empty V => exact ⟨[], .nil _, by simp [Uses], rfl⟩
  | @add V i j k hi hj hne he _ ih =>
    obtain ⟨M, hm, hM, hlen⟩ := ih
    refine ⟨(i,j) :: M, .pair hi hj hne hm, ?_, by simp [hlen]⟩
    intro l r hlr
    rcases List.mem_cons.mp hlr with h | h
    · cases h
      exact he
    · exact hM l r h

omit [DecidableEq α] in
theorem crossing_eq_length (X : α → Bool) (h : Uses (fun i j => X i ≠ X j) M) :
    crossing X M = M.length := by
  unfold crossing
  induction M with
  | nil => rfl
  | cons e M ih =>
    rcases e with ⟨i,j⟩
    rw [edgeSum, ite_eq_right (h i j List.mem_cons_self), List.length_cons,
      ih (fun k l hkl => h k l (List.mem_cons_of_mem _ hkl)), Nat.add_comm]

private theorem indicator_sum (V C : Finset α) :
    (∑ i ∈ V, if i ∈ C then 1 else 0) ≤ C.card := by
  rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
  exact card_le_card inter_subset_right

theorem Matching.cover_bound (hm : Matching V M) (X : α → Bool) (C : Finset α)
    (hc : ∀ i j, (i,j) ∈ M → X i ≠ X j → i ∈ C ∨ j ∈ C) :
    crossing X M ≤ C.card := by
  apply le_trans _ (indicator_sum V C)
  apply hm.charge
  intro i j hij
  by_cases h : X i = X j
  · simp [h]
  rcases hc i j hij h with hi | hj
  · simp [hi, h]
  · simp [hj, h]

/-- A bound on all disagreeing matchings gives a small vertex cover. -/
theorem disagreement_cover (V : Finset α) (E : α → α → Prop) (X : α → Bool) {B : ℕ}
    (hb : ∀ M, Matching V M → Uses E M → crossing X M ≤ B) :
    ∃ C : Finset α, C.card ≤ 2 * B ∧
      ∀ i ∈ V, ∀ j ∈ V, E i j → X i ≠ X j → i ∈ C ∨ j ∈ C := by
  obtain ⟨k, hk, C, _, hs, hcover⟩ := Centering.matching_cover (V := V)
    (fun i j => E i j ∧ X i ≠ X j) (fun _ _ h => h.2 rfl)
  obtain ⟨M, hm, hM, hlen⟩ := realize hk
  have hsize := hb M hm (fun i j h => (hM i j h).1)
  rw [crossing_eq_length X (fun i j h => (hM i j h).2), hlen] at hsize
  exact ⟨C, hs.trans (Nat.mul_le_mul_left _ hsize),
    fun i hi j hj he hx => hcover i hi j hj ⟨he, hx⟩⟩

/-- Each original mark adds at most one partner. Each disagreeing edge of
the maintained matching adds at most two endpoints. -/
private theorem partner_marks (hm : Matching V M) (X : α → Bool) (C : Finset α) :
    ∃ B : Finset α, B.card ≤ (∑ i ∈ V, if i ∈ C then 1 else 0) + 2 * crossing X M ∧
      ∀ i j, Adjacent M i j → j ∈ C ∨ X i ≠ X j → i ∈ B := by
  let w := fun i => if i ∈ C then 1 else (0 : ℕ)
  let mark := fun i j => if j ∈ C ∨ X i ≠ X j then ({i} : Finset α) else ∅
  have hmark (i j : α) : (mark i j).card ≤ w j + (if X i = X j then 0 else 1) := by
    by_cases hj : j ∈ C <;> by_cases hx : X i = X j <;> simp [mark, w, hj, hx]
  induction hm with
  | nil => exact ⟨∅, by simp, by simp [Adjacent]⟩
  | @pair V i j M hi hj hne _ ih =>
    obtain ⟨B, hsize, hB⟩ := ih
    refine ⟨mark i j ∪ (mark j i ∪ B), ?_, ?_⟩
    · have h₁ := card_union_le (mark i j) (mark j i ∪ B)
      have h₂ := card_union_le (mark j i) B
      have h₃ := hmark i j
      have h₄ := hmark j i
      simp only [eq_comm (a := X j) (b := X i)] at h₄
      have h₅ := sum_erase_add V w hi
      have h₆ := sum_erase_add (V.erase i) w (mem_erase.mpr ⟨hne.symm, hj⟩)
      change B.card ≤ (∑ k ∈ (V.erase i).erase j, w k) + 2 * crossing X M at hsize
      change _ ≤ (∑ k ∈ V, w k) + 2 * crossing X ((i,j) :: M)
      unfold crossing at hsize ⊢
      rw [edgeSum]
      omega
    · intro k l hkl hbad
      rcases hkl with hkl | hkl
      · rcases List.mem_cons.mp hkl with h | h
        · cases h
          exact mem_union_left _ (by simp [mark, hbad])
        · exact mem_union_right _ (mem_union_right _ (hB k l (.inl h) hbad))
      · rcases List.mem_cons.mp hkl with h | h
        · cases h
          exact mem_union_right _ (mem_union_left _ (by simp [mark, hbad]))
        · exact mem_union_right _ (mem_union_right _ (hB k l (.inr h) hbad))

/-- Separation by the exceptional set. -/
def Across (A : Finset α) (i j : α) : Prop := ¬ (i ∈ A ↔ j ∈ A)

variable {A : Finset α} {g : α → α → ℝ} {u : ℝ} {H T : List (α × α)} {B : ℕ}

omit [DecidableEq α] in
private theorem Across.flip {i j : α} (h : Across A i j) : Across A j i :=
  fun he => h he.symm

private theorem same_side {i j k : α} (hij : Across A i j) (hik : Across A i k) :
    k ∈ A ↔ j ∈ A := by
  by_cases hi : i ∈ A <;> simp [Across, hi] at hij hik <;> simp [hij, hik]

/-- At one visit, previously chosen crossing edges may have length up to
`4u`, while every crossing pair of length at most `u` has a matched endpoint. -/
structure Maintained (V A : Finset α) (g : α → α → ℝ) (u : ℝ) (M : List (α × α)) : Prop where
  matching : Matching V M
  short : Uses (fun i j => Across A i j ∧ g i j ≤ 4 * u) M
  incident : ∀ i ∈ V, ∀ j ∈ V, Across A i j → g i j ≤ u →
    (∃ k, Adjacent M i k) ∨ (∃ k, Adjacent M j k)

private theorem Maintained.neighbor (hm : Maintained V A g u M) (hs : ∀ i j, g i j = g j i)
    {i k : α} (hk : Adjacent M i k) : k ∈ V ∧ Across A i k ∧ g i k ≤ 4 * u := by
  rcases hk with hk | hk
  · exact ⟨(hm.matching.ends hk).2.1, hm.short _ _ hk⟩
  · obtain ⟨hc, hshort⟩ := hm.short _ _ hk
    exact ⟨(hm.matching.ends hk).1, Across.flip hc, (hs i k).trans_le hshort⟩

/-- Every disagreeing tested edge either meets a same-side mark directly
or has a two-edge path through the maintained matching. -/
theorem path_transfer (X : α → Bool) (hu : 0 ≤ u) (hs : ∀ i j, g i j = g j i)
    (htri : ∀ i j k, g i k ≤ g i j + g j k) (hm : Maintained V A g u M)
    (hin : Covers A (fun i j => g i j ≤ 5 * u) H)
    (hout : ∀ L, Matching (V \ A) L → Uses (fun i j => g i j ≤ 5 * u) L → crossing X L ≤ B)
    (ht : Matching V T) (hshort : Uses (fun i j => g i j ≤ u) T) :
    crossing X T ≤ 4 * (crossing X H + B) + 2 * crossing X M := by
  obtain ⟨I, hi, hI⟩ := disagreement_cover A (fun i j => g i j ≤ 5 * u) X
    (fun _ hL hG => hin.matching X hL hG)
  obtain ⟨O, ho, hO⟩ := disagreement_cover (V \ A) _ X hout
  let C := I ∪ O
  have hc : C.card ≤ 2 * (crossing X H + B) := by
    unfold C
    have := card_union_le I O
    omega
  have hside (i j : α) (hiv : i ∈ V) (hjv : j ∈ V) (hij : i ∈ A ↔ j ∈ A)
      (hij' : g i j ≤ 5 * u) (hx : X i ≠ X j) : i ∈ C ∨ j ∈ C := by
    by_cases ha : i ∈ A
    · exact (hI i ha j (hij.mp ha) hij' hx).imp (mem_union_left _) (mem_union_left _)
    · have hj := mt hij.mpr ha
      exact (hO i (mem_sdiff.mpr ⟨hiv, ha⟩) j (mem_sdiff.mpr ⟨hjv, hj⟩) hij' hx).imp
        (mem_union_right _) (mem_union_right _)
  obtain ⟨P, hp, hP⟩ := partner_marks hm.matching X C
  have hbridge (i j : α) (hjv : j ∈ V) (hij : Across A i j) (hij' : g i j ≤ u)
      (hx : X i ≠ X j) (hmark : ∃ k, Adjacent M i k) : i ∈ C ∪ P ∨ j ∈ C ∪ P := by
    obtain ⟨k, hk⟩ := hmark
    by_cases hxi : X i = X k
    · obtain ⟨hkv, hik, hik'⟩ := hm.neighbor hs hk
      have hkj : g k j ≤ 5 * u := by linarith only [htri k i j, hs k i, hik', hij']
      have hx' : X k ≠ X j := fun h => hx (hxi.trans h)
      rcases hside k j hkv hjv (same_side hij hik) hkj hx' with hkC | hjC
      · exact .inl (mem_union_right _ (hP i k hk (.inl hkC)))
      · exact .inr (mem_union_left _ hjC)
    · exact .inl (mem_union_right _ (hP i k hk (.inr hxi)))
  apply le_trans (ht.cover_bound X (C ∪ P) ?_)
  · have hsum := indicator_sum V C
    have hsize := card_union_le C P
    omega
  intro i j hij hx
  obtain ⟨hiv, hjv, _⟩ := ht.ends hij
  have hij' := hshort i j hij
  by_cases hac : i ∈ A ↔ j ∈ A
  · have hsmall : g i j ≤ 5 * u := by linarith only [hij', hu]
    exact (hside i j hiv hjv hac hsmall hx).imp (mem_union_left _) (mem_union_left _)
  · rcases hm.incident i hiv j hjv hac hij' with hmark | hmark
    · exact hbridge i j hjv hac hij' hx hmark
    · exact (hbridge j i hiv (Across.flip hac) ((hs j i).trans_le hij') hx.symm hmark).symm

/-- The threshold constants in the conditional matching argument. The
resulting bound applies to the matching predicate used by centering. -/
theorem conditional_matching (X : α → Bool) (hu : 0 ≤ u) (hs : ∀ i j, g i j = g j i)
    (htri : ∀ i j k, g i k ≤ g i j + g j k) (hm : Maintained V A g u M)
    (hin : Covers A (fun i j => g i j ≤ 5 * u) H)
    (d₀ : α → α → ℝ) (hout : ∀ i ∈ V \ A, ∀ j ∈ V \ A, d₀ i j ≤ 2 * g i j)
    (hbirth : ∀ L, Matching V L → Uses (fun i j => d₀ i j ≤ 10 * u) L → crossing X L ≤ B)
    {k : ℕ} (ht : Centering.HasMatching (fun i j => g i j ≤ u ∧ X i ≠ X j) V k) :
    k ≤ 4 * (crossing X H + B) + 2 * crossing X M := by
  obtain ⟨L, hL, hE, hlen⟩ := realize ht
  rw [← hlen, ← crossing_eq_length X (M := L) (fun i j hij => (hE i j hij).2)]
  apply path_transfer X hu hs htri hm hin _ hL (fun i j hij => (hE i j hij).1)
  intro T hT hshort
  apply hbirth T (hT.mono sdiff_subset)
  intro i j hij
  obtain ⟨hi, hj, _⟩ := hT.ends hij
  linarith only [hout i hi j hj, hshort i j hij]

end SFM.Crossing
