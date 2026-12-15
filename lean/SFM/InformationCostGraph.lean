module

public import SFM.InformationCostClock

/-!
# Building permanent graphs on a public history

At a fixed scale, a visit adds an entire succession of deficient
crossing matchings. The chosen list depends only on the older graph
and the current graph of eligible pairs. Reversing that list for
serialization preserves the order of batch insertions in the graph
history. No intermediate prefix of a matching has to be a valid batch.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable {L Ω T : Type*} [Fintype L] [Fintype Ω]

private theorem visit_adds {G : L → L → Prop} {M D : List (L × L)}
    (h : Crossing.Visit univ G M D) :
    ∃ A, D = A ++ M ∧ Crossing.Uses G A := by
  induction h with
  | done _ => exact ⟨[], by simp, by simp [Crossing.Uses]⟩
  | @step H K B c hm hg hc hdef rest ih =>
    obtain ⟨A, hA, hG⟩ := ih
    refine ⟨A ++ B, by rw [List.append_assoc, hA], ?_⟩
    intro i j h
    exact (List.mem_append.mp h).elim (hG i j) (hg i j)

/-- Each state carries the insertion proof for its complete older graph. -/
abbrev Graph (L : Type*) [Fintype L] :=
  { D : List (L × L) // Crossing.History univ D }

theorem can_extend (G : L → L → Prop) (D : Graph L) :
    ∃ A, Crossing.Uses G A ∧ Crossing.History univ (A ++ D.val) ∧
      Crossing.Covers univ G (A ++ D.val) := by
  obtain ⟨K, hK⟩ := Crossing.exists_visit (Subset.refl univ) G D.property
  obtain ⟨A, hA, hG⟩ := visit_adds hK
  obtain ⟨hh, hc, _⟩ := hK.result (Subset.refl univ) D.property
  rw [hA] at hh hc
  exact ⟨A, hG, hh, hc⟩

/-- An idle posterior cannot register a second batch of the same graph. -/
def additions (G : L → L → Prop) (D : Graph L) :=
  if Crossing.Covers univ G D.val then [] else Classical.choose (can_extend G D)

theorem additions_done {G : L → L → Prop} {D : Graph L} (h : Crossing.Covers univ G D.val) :
    additions G D = [] := by rw [additions, ite_eq_left h]

theorem addition_spec (G : L → L → Prop) (D : Graph L) :
    Crossing.Uses G (additions G D) ∧ Crossing.History univ (additions G D ++ D.val) ∧
    Crossing.Covers univ G (additions G D ++ D.val) := by
  by_cases h : Crossing.Covers univ G D.val
  · rw [additions_done h, List.nil_append]
    exact ⟨by simp [Crossing.Uses], D.property, h⟩
  · rw [additions, ite_eq_right h]
    exact Classical.choose_spec (can_extend G D)

variable (H : History Ω T) (X : L → Ω → Bool) (d : ℝ)

/-- A possible graph visit depends on the ordinary posterior. -/
def eligible (t : ℕ) (a : Ω) (i j : L) :=
  prob (kernel H.μ (H.info t) a) (fun x => X i x ≠ X j x) ≤ d

def priorGraph : ℕ → Ω → Graph L
  | 0, _ => ⟨[], .empty⟩
  | t+1, a =>
    let old := priorGraph t a
    let g := eligible H X d t a
    ⟨additions g old ++ old.val, (addition_spec g old).2.1⟩

def batch (t : ℕ) (a : Ω) :=
  additions (eligible H X d t a) (priorGraph H X d t a)

theorem graph_succ (t : ℕ) (a : Ω) : (priorGraph H X d (t+1) a).val =
    batch H X d t a ++ (priorGraph H X d t a).val := by
  rw [priorGraph]
  rfl

theorem complete (t : ℕ) (a : Ω) :
    Crossing.Covers univ (eligible H X d t a) (priorGraph H X d (t+1) a).val := by
  rw [graph_succ]
  exact (addition_spec _ _).2.2

theorem batch_length (t : ℕ) (a : Ω) :
    (batch H X d t a).length ≤ capacity L := by
  have h := Crossing.insertion_bound (priorGraph H X d (t+1) a).property
  rw [graph_succ, List.length_append, card_univ] at h
  exact (Nat.le_add_right _ _).trans h

omit [Fintype L] in
theorem eligible_public {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    eligible H X d t a = eligible H X d t b := by
  unfold eligible
  rw [fiber_eq _ _ he]

theorem graph_public {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    priorGraph H X d t a = priorGraph H X d t b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp := H.refines t _ _ he
    apply Subtype.ext
    rw [graph_succ, graph_succ, batch, batch, ih hp, eligible_public H X d hp]

theorem batch_public {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    batch H X d t a = batch H X d t b := by
  rw [batch, batch, graph_public H X d he, eligible_public H X d he]

/-- The slots run from the oldest newly added edge to the most recent. -/
def entry (k : ℕ) (a : Ω) :=
  (batch H X d (k / slots L) a).reverse[k % slots L]?

theorem entry_at {r : ℕ} (hr : r < slots L) (t : ℕ) (a : Ω) :
    entry H X d (slots L * t + r) a = (batch H X d t a).reverse[r]? := by
  rw [entry, Nat.mul_add_div (slots_pos L), Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem entry_none (t : ℕ) (a : Ω) :
    entry H X d (flagSlot L t) a = none := by
  rw [flagSlot, entry_at H X d (show capacity L < slots L by unfold slots; omega)]
  exact List.getElem?_eq_none (by rw [List.length_reverse]; exact batch_length _ _ _ _ _)

theorem entry_public (k : ℕ) (a b : Ω)
    (he : (stretch L H).info (k+1) a = (stretch L H).info (k+1) b) :
    entry H X d k a = entry H X d k b := by
  have h := (stretch L H).refines k a b he
  change H.info (k / slots L) a = H.info (k / slots L) b at h
  rw [entry, entry, batch_public H X d h]

/-- A present entry lies strictly before the transition to the next
posterior, even in a full-length batch. -/
theorem entry_rare {k : ℕ} {a : Ω} {i j : L}
    (he : entry H X d k a = some (i,j)) :
    prob (kernel (stretch L H).μ ((stretch L H).info (k+1)) a)
      (fun x => X i x ≠ X j x) ≤ d := by
  unfold entry at he
  have hm := List.mem_reverse.mp (List.mem_of_getElem? he)
  obtain ⟨hr, _⟩ := List.getElem?_eq_some_iff.mp he
  rw [List.length_reverse] at hr
  have hcap := hr.trans_le (batch_length H X d _ a)
  have hle : k % slots L + 1 < slots L := by unfold slots at *; omega
  have hdiv : (k+1) / slots L = k / slots L := by
    calc
      _ = (slots L * (k / slots L) + (k % slots L + 1)) / slots L := by
        rw [← Nat.add_assoc, Nat.div_add_mod]
      _ = _ := by rw [Nat.mul_add_div (slots_pos L), Nat.div_eq_of_lt hle, Nat.add_zero]
  change prob (kernel H.μ (H.info ((k+1) / slots L)) a) _ ≤ d
  rw [hdiv]
  exact (addition_spec (eligible H X d (k / slots L) a)
    (priorGraph H X d (k / slots L) a)).1 i j hm

end
end SFM.InformationCost
