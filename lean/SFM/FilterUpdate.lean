module

public import SFM.FilterGreedy

/-!
# One complete graph sweep

First extend the cover by a maximal matching of as yet uncovered
exceptions. Then each dyadic scale updates its inside graph, retires
crossing edges and greedily replenishes them. The operations only inspect
the two distance tables and the stored graph data.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L : Type*} [Fintype L] {A B : Finset L} {d g : L → L → ℝ} {u : ℝ}

structure Extend (A : Finset L) (d g : L → L → ℝ) where
  pairs : List (L × L)
  matching : Crossing.Matching (univ \ A) pairs
  short : Crossing.Uses (fun i j => g i j < d i j / 2) pairs
  maximal : Maximal (univ \ A) (fun i j => g i j < d i j / 2) pairs

def enlarge (A : Finset L) (d g : L → L → ℝ)
    (h : ∀ i, ¬g i i < d i i / 2) : Extend A d g :=
  let h₀ := greedy (Crossing.Matching.nil (univ \ A)) (fun i j => g i j < d i j / 2) h
  ⟨h₀.choose, by simpa using h₀.choose_spec.1, h₀.choose_spec.2.1, by
    simpa using h₀.choose_spec.2.2⟩

namespace Extend
variable (E : Extend A d g)

def next := A ∪ touched E.pairs

theorem growing : A ⊆ E.next := subset_union_left

theorem outside (i : L) (hi : i ∈ univ \ E.next) (j : L) (hj : j ∈ univ \ E.next) :
    d i j ≤ 2 * g i j := by
  have hi' := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hi).2)
  have hj' := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hj).2)
  have hn : ¬g i j < d i j / 2 :=
    fun h => (E.maximal i (mem_sdiff.mpr ⟨mem_univ _, hi'.1⟩) j
      (mem_sdiff.mpr ⟨mem_univ _, hj'.1⟩) h).elim hi'.2 hj'.2
  linarith

theorem strict (h : E.pairs ≠ []) : A.card < E.next.card := by
  refine card_lt_card (ssubset_def.mpr ⟨E.growing, ?_⟩)
  obtain ⟨⟨i,j⟩, he⟩ := List.exists_mem_of_ne_nil E.pairs h
  intro hs
  have ht : i ∈ touched E.pairs := (touches _ _).mpr ⟨j, .inl he⟩
  exact (mem_sdiff.mp (E.matching.ends he).1).2 (hs (mem_union_right _ ht))

end Extend

/-- The crossing list is oriented from the current exceptional set
towards its complement. There is no bound on the length of old edges
before a new observation's retirement pass. -/
structure Data (A : Finset L) where
  inside : List (L × L)
  history : Crossing.History A inside
  outer : List (L × L)
  pairing : Crossing.Matching univ outer
  directed : Crossing.Uses (fun i j => i ∈ A ∧ j ∉ A) outer

def empty (A : Finset L) : Data A := ⟨[], .empty, [], .nil _, by simp [Crossing.Uses]⟩

def remains (B : Finset L) (g : L → L → ℝ) (u : ℝ) (p : L × L) : Bool :=
  decide (p.2 ∉ B ∧ g p.1 p.2 ≤ 4 * u)

def held (P : Data A) (B : Finset L) (g : L → L → ℝ) (u : ℝ) :=
  P.outer.filter (remains B g u)

theorem held_iff (P : Data A) (i j : L) :
    (i,j) ∈ held P B g u ↔ (i,j) ∈ P.outer ∧ j ∉ B ∧ g i j ≤ 4 * u := by
  simp [held, remains]

structure Refresh (P : Data A) (B : Finset L) (g : L → L → ℝ) (u : ℝ) where
  inner : List (L × L)
  short : Crossing.Uses (fun i j => g i j ≤ 5 * u) inner
  history : Crossing.History B (inner ++ P.inside)
  covers : Crossing.Covers B (fun i j => g i j ≤ 5 * u) (inner ++ P.inside)
  outer : List (L × L)
  cheap : Crossing.Uses (fun i j => i ∈ B ∧ j ∉ B ∧ g i j ≤ u) outer
  active : Crossing.Maintained univ B g u (outer ++ held P B g u)

namespace Refresh
variable {P : Data A} (R : Refresh P B g u)

def next (hab : A ⊆ B) : Data B where
  inside := R.inner ++ P.inside
  history := R.history
  outer := R.outer ++ held P B g u
  pairing := R.active.matching
  directed := by
    intro i j he
    rcases List.mem_append.mp he with h | h
    · exact ⟨(R.cheap i j h).1, (R.cheap i j h).2.1⟩
    · obtain ⟨hh, hj, _⟩ := (held_iff P i j).mp h
      exact ⟨hab (P.directed i j hh).1, hj⟩

end Refresh

omit [Fintype L] in
private theorem path {H K : List (L × L)} {E : L → L → Prop}
    (h : Crossing.Visit B E H K) :
    ∃ D, K = D ++ H ∧ Crossing.Uses E D := by
  induction h with
  | done => exact ⟨[], by simp, by simp [Crossing.Uses]⟩
  | @step H K M c hm he hc hd h ih =>
    obtain ⟨D, hD, hg⟩ := ih
    refine ⟨D ++ M, by rw [List.append_assoc, hD], ?_⟩
    intro i j h
    exact (List.mem_append.mp h).elim (hg i j) (he i j)

theorem refreshable (P : Data A) (hab : A ⊆ B) (hg : ∀ i j, g i j = g j i)
    (hu : 0 ≤ u) : Nonempty (Refresh P B g u) := by
  obtain ⟨H, h⟩ := Crossing.exists_visit (Subset.refl B) (fun i j => g i j ≤ 5 * u)
    (P.history.mono hab)
  obtain ⟨h₁, h₂, _⟩ := h.result (Subset.refl B) (P.history.mono hab)
  obtain ⟨D, rfl, hd⟩ := path h
  obtain ⟨O, ho, hc, hm⟩ := greedy (P.pairing.filter (remains B g u))
    (fun i j => i ∈ B ∧ j ∉ B ∧ g i j ≤ u) (fun _ h => h.2.1 h.1)
  refine ⟨⟨D, hd, h₁, h₂, O, hc, ho, ?_, ?_⟩⟩
  · intro i j he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨hi, hj, ht⟩ := hc i j he
      exact ⟨by simp [Crossing.Across, hi, hj], by linarith⟩
    · obtain ⟨he, hj, ht⟩ := (held_iff P i j).mp he
      have hi := hab (P.directed i j he).1
      exact ⟨by simp [Crossing.Across, hi, hj], ht⟩
  · intro i hi j hj ha hshort
    rw [← touches, ← touches]
    by_cases e : i ∈ B
    · exact hm i hi j hj ⟨e, fun hj' => ha (iff_of_true e hj'), hshort⟩
    · have ej : j ∈ B := by_contra fun hj' => ha (iff_of_false e hj')
      exact (hm j hj i hi ⟨ej, e, (hg j i).trans_le hshort⟩).symm

def refresh (P : Data A) (hab : A ⊆ B) (hg : ∀ i j, g i j = g j i)
    (hu : 0 ≤ u) : Refresh P B g u :=
  Classical.choice (refreshable P hab hg hu)

end
end SFM.FilterSweep
