module

public import SFM.InformationCostProjection

/-!
# Reconstructing the frozen words from prefix weights

A local computation takes the prior bits X, the unnormalized row weights
W at each prefix and the row predicate E for each new exclusion. The
threshold graph, its added edges, and the word on each hypothetical row
are then determined. The equality with the execution journals needs
agreement only up through the current observation.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Budget Resample Movement Information RelativeGain Ticks
open scoped Classical
noncomputable section

variable {L I V T ε : Type*} [Fintype L] [Fintype I] [Fintype V]
    (X : L → I → Bool) (W : ℕ → I → ℝ) (E : ℕ → I → Prop)
    (s : Scale) (n R : ℕ)

def rowEligible (w : I → ℝ) (d : ℝ) (i j : L) : Prop :=
  prob w (fun x => X i x ≠ X j x) / (∑ x, w x) ≤ d

/-- Use the same deterministic batch selection as in the execution
history. The graph before time t uses only weights at times less than t. -/
def rowGraph (d : ℝ) : ℕ → Graph L
  | 0 => ⟨[], .empty⟩
  | t+1 =>
    let old := rowGraph d t
    let g := rowEligible X (W t) d
    ⟨additions g old ++ old.val, (addition_spec g old).2.1⟩

def rowEntry (d : ℝ) (k : ℕ) : Option (L × L) :=
  let t := k / slots L
  (additions (rowEligible X (W t) d) (rowGraph X W d t)).reverse[k % slots L]?

def rowSymbol (d : ℝ) (k : ℕ) (x : I) : Option Bool :=
  match rowEntry X W d k with
  | none => if s.p (-31360000) ≤ d ∧ k = flagSlot L (k / slots L) ∧ E (k / slots L) x
    then some true else none
  | some (i,j) => if X i x ≠ X j x then some (X i x) else none

def rowRecords (t : ℕ) : Records I (Levels n) (fun _ => Fin (horizon L R) → Option Bool) :=
  ⟨fun l => word (horizon L R) (rowSymbol X W E s (unit l)) (stamp L t), unit, unit_pos⟩

private theorem rowGraph_causal {W' : ℕ → I → ℝ} (d : ℝ) {t : ℕ}
    (h : ∀ j, j < t → W j = W' j) :
    rowGraph X W d t = rowGraph X W' d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    apply Subtype.ext
    simp only [rowGraph, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h t (Nat.lt_succ_self _)]

theorem records_causal {W' : ℕ → I → ℝ} {E' : ℕ → I → Prop} {t : ℕ}
    (hw : ∀ j, j ≤ t → W j = W' j) (he : ∀ j, j ≤ t → E j = E' j) :
    rowRecords X W E s n R t = rowRecords X W' E' s n R t := by
  unfold rowRecords
  congr 1
  funext l x k
  by_cases hk : k.val < stamp L t
  · have hj := Nat.div_le_div_right (c := slots L) hk.le
    rw [stamp_div] at hj
    have hg := rowGraph_causal X W (W' := W') (unit l)
      (fun j (h : j < k.val / slots L) => hw j (h.le.trans hj))
    simp only [word, rowSymbol, rowEntry, hw _ hj, he _ hj, hg]
  · simp [word, hk]

variable (row : V → I) (H : History V T) (erase : ε → V → Option ℕ)

theorem replay_graph {d : ℝ} {a : V} {t : ℕ}
    (h : ∀ j, j < t → eligible H (bits row X) d j a = rowEligible X (W j) d) :
    priorGraph H (bits row X) d t a = rowGraph X W d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    apply Subtype.ext
    rw [graph_succ, batch, h t (Nat.lt_succ_self _),
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), rowGraph]

theorem replay_entry {d : ℝ} {a : V} {k : ℕ}
    (h : ∀ j, j ≤ k / slots L → eligible H (bits row X) d j a = rowEligible X (W j) d) :
    entry H (bits row X) d k a = rowEntry X W d k := by
  rw [entry, batch, h _ le_rfl, replay_graph X W row H (fun j hj => h j hj.le)]
  rfl

omit [Fintype V] in
theorem mapped_removal (L : Type*) [Fintype L] (x : V) (k : ℕ) :
    (∃ e, liftErase L erase e x = some k) ↔
      k = flagSlot L (k / slots L) ∧ ∃ e, erase e x = some (k / slots L) := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp he
    have hdiv : flagSlot L t / slots L = t := by
      rw [flagSlot, Nat.mul_add_div (slots_pos L), Nat.div_eq_of_lt
        (show capacity L < slots L by unfold slots; omega), Nat.add_zero]
    rw [hdiv]
    exact ⟨rfl, e, ht⟩
  · rintro ⟨hk, e, he⟩
    exact ⟨e, by rw [liftErase, he, Option.map_some, ← hk]⟩

theorem replay_word (u : Stop H) (l : Levels n) (x : V)
    (hw : ∀ j, j ≤ u.time x →
      eligible H (bits row X) (unit l) j x = rowEligible X (W j) (unit l))
    (he : ∀ j, j ≤ u.time x → ((∃ e, erase e x = some j) ↔ E j (row x))) :
    (records (bits row X) s n R erase u).record l x =
      (rowRecords X W E s n R (u.time x)).record l (row x) := by
  funext k
  by_cases hk : k.val < stamp L (u.time x)
  · have hj := Nat.div_le_div_right (c := slots L) hk.le
    rw [stamp_div] at hj
    have hentry := replay_entry X W row H (k := k.val) (fun j h => hw j (h.trans hj))
    simp only [records_at, Journal.logbook, rowRecords, word, ite_eq_left hk,
      Journal.symbol, books, hentry, rowSymbol, bits, mapped_removal, he _ hj]
    cases rowEntry X W (unit l) k.val <;> rfl
  · simp [records_at, Journal.logbook, rowRecords, word, hk]

end
end SFM.InformationCost
