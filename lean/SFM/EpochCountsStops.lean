module
public import SFM.EpochCountsSelection
public import SFM.InformationCostHistory

/-!
# Endpoint-specific stopping times from the greedy history

An endpoint stops at its first selected edge within a given epoch, or
at the end of the epoch. Since the selected matching is persistent,
this construction gives the exact selection time for both endpoints.
-/

@[expose] public section
namespace SFM.EpochCounts.Selection.Offers
open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {L Ω T E : Type*} [Fintype Ω] {H : History Ω T} {N : ℕ}
  (O : Offers H L) (u v : E → Stop H)

def Due (N : ℕ) (i : L) (e : E) (a : Ω) (t : ℕ) :=
  (v e).time a ≤ t ∨ ((u e).time a ≤ t ∧ ∃ p ∈ O.final N a,
    p.chosen ≤ t ∧ p.birth = (u e).time a ∧ p.endpoint i)

theorem due_by (N : ℕ) (i : L) (e : E) (a : Ω) :
    ∃ t, O.Due u v N i e a t := ⟨(v e).time a, Or.inl le_rfl⟩

theorem due_known {i : L} {e : E} {a b : Ω} {t : ℕ}
    (he : H.info t a = H.info t b) (h : O.Due u v N i e a t) :
    O.Due u v N i e b t := by
  rcases h with h|⟨hu,p,hp,ht,hb,hi⟩
  · exact Or.inl ((v e).known _ _ _ he h ▸ h)
  · have hx := (u e).known _ _ _ he hu
    exact Or.inr ⟨hx ▸ hu,p,O.public_record N he p ht hp,ht,hb.trans hx,hi⟩

def first (N : ℕ) (i : L) (e : E) (a : Ω) := Nat.find (O.due_by u v N i e a)

theorem first_due (N : ℕ) (i : L) (e : E) (a : Ω) :
    O.Due u v N i e a (O.first u v N i e a) := Nat.find_spec _

theorem first_le {i : L} {e : E} {a : Ω} {t : ℕ}
    (h : O.Due u v N i e a t) : O.first u v N i e a ≤ t := Nat.find_min' _ h

def stop (N : ℕ) (i : L) (e : E) : Stop H where
  time := O.first u v N i e
  known := by
    intro t a b he ha
    have h := O.first_le u v (O.due_known u v (H.earlier ha he) (O.first_due u v N i e a))
    exact le_antisymm (O.first_le u v
      (O.due_known u v (H.earlier (h.trans ha) he.symm) (O.first_due u v N i e b))) h

theorem stop_le (N : ℕ) (i : L) (e : E) (a : Ω) :
    (O.stop u v N i e).time a ≤ (v e).time a :=
  O.first_le u v (Or.inl le_rfl)

variable (hv : InformationCost.Intervals N u v)

def calendar : Calendar H L E N where
  birth := u
  visit := O.stop u v N
  order i e a := by
    rcases O.first_due u v N i e a with h|h
    · exact (hv.order e a).trans h
    · exact h.1
  horizon i e a := (O.stop_le u v N i e a).trans (hv.last e a)
  separate i _ a e f he hf := hv.disjoint _ a e f
    ⟨he.1,he.2.trans_le (O.stop_le u v N i e a)⟩
    ⟨hf.1,hf.2.trans_le (O.stop_le u v N i f a)⟩

theorem selected {i : L} {e : E} {a : Ω} {p : MatchedPair L} (hp : p ∈ O.final N a)
    (hb : p.birth = (u e).time a) (hu : (u e).time a ≤ p.chosen)
    (ht : p.chosen ≤ (v e).time a) (hi : p.endpoint i) :
    (O.stop u v N i e).time a = p.chosen := by
  refine le_antisymm (O.first_le u v (Or.inr ⟨hu,p,hp,le_rfl,hb,hi⟩)) ?_
  rcases O.first_due u v N i e a with he | ⟨_,q,hq,ht',hb',hi'⟩
  · exact ht.trans he
  · rw [O.compatible a (N+1) _ hp _ hq (hb.trans hb'.symm) _ hi hi']
    exact ht'

theorem sees {e : E} {a : Ω} {p : MatchedPair L} (hp : p ∈ O.final N a)
    (hb : p.birth = (u e).time a) (hu : (u e).time a ≤ p.chosen)
    (ht : p.chosen ≤ (v e).time a) :
    (O.calendar u v hv).Sees a e p :=
  ⟨hb.symm,O.selected u v hp hb hu ht (Or.inl rfl),O.selected u v hp hb hu ht (Or.inr rfl)⟩

include hv in
/-- The same record is valid for both the matching ticks and the
endpoint-specific movement budgets. -/
theorem matched {a : Ω}
    (h : ∀ p ∈ O.final N a, ∃ e, p.birth = (u e).time a ∧
      (u e).time a < p.chosen ∧ p.chosen ≤ (v e).time a) :
    EpochMatching (O.final N a) := by
  refine ⟨?_, O.compatible a (N+1)⟩
  intro p hp q hq hb
  obtain ⟨e,he,_,he'⟩ := h p hp
  obtain ⟨f,hf,hf',hf''⟩ := h q hq
  by_contra! ht
  rw [he,hf] at hb
  rw [hf] at ht
  have heq := hv.disjoint ((u f).time a) a e f
    ⟨hb.le,ht.trans_le he'⟩ ⟨le_rfl,hf'.trans_le hf''⟩
  rw [heq] at hb
  exact lt_irrefl _ hb

end
end SFM.EpochCounts.Selection.Offers
