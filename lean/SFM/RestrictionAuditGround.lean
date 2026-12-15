module

public import SFM.RestrictionAuditPadding

/-!
# The representative state after identifications

All intermediate free ground sets are initial segments of the naturals.
The representative map retains the original identity of each free label.
Thus a state with a changing number of labels has a single fixed type,
and comparisons still refer to the original coordinates and two fixed bits.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

abbrev Index (n : ℕ) := Bool ⊕ Fin n

def bit (X : Finset (Fin n)) : Index n → Bool
  | .inl b => b
  | .inr i => decide (i ∈ X)

def designated (f : Finset (Fin n) → ℝ) : Finset (Fin n) :=
  (SignBase.exists_minValue f).choose

theorem designated_minimum (f : Finset (Fin n) → ℝ) : IsMinimizer f (designated f) :=
  fun S => (SignBase.exists_minValue f).choose_spec.ge.trans (SignBase.minValue_le f S)

structure Ground (n : ℕ) where
  size : ℕ
  labels : Labels (Fin n) (Fin size)
  rep : Fin size → Fin n
  valid : ∀ i, labels (rep i) = .inr i

namespace Ground

def start (n : ℕ) : Ground n := ⟨n, original _, id, fun _ => rfl⟩

variable (g : Ground n)

def origin : Index g.size → Index n := Sum.map id g.rep

theorem rep_injective : Function.Injective g.rep := by
  intro i j he
  have h := congrArg g.labels he
  rwa [g.valid, g.valid, Sum.inr.injEq] at h

theorem origin_injective : Function.Injective g.origin := by
  rintro (a | i) (b | j) <;> simp [origin, g.rep_injective.eq_iff]

theorem size_le : g.size ≤ n := by
  simpa using Fintype.card_le_of_injective _ g.rep_injective

def project (X : Finset (Fin n)) : Finset (Fin g.size) :=
  univ.filter fun i => g.rep i ∈ X

@[simp] theorem mem_project (X : Finset (Fin n)) (i : Fin g.size) :
    i ∈ g.project X ↔ g.rep i ∈ X := by simp [project]

theorem project_expand (S : Finset (Fin g.size)) : g.project (expand g.labels S) = S := by
  ext i
  simp [g.valid, selected]

theorem retained {X : Finset (Fin n)} (hx : Retains g.labels X) :
    expand g.labels (g.project X) = X := by
  obtain ⟨S, rfl⟩ := hx
  rw [project_expand]

theorem project_bit (X : Finset (Fin n)) (i : Index g.size) :
    bit (g.project X) i = bit X (g.origin i) := by
  cases i <;> simp [bit, origin]

theorem fixed (h : g.size = 0) {f : Finset (Fin n) → ℝ}
    (hx : Retains g.labels (designated f)) :
    IsMinimizer f (expand g.labels ∅) := by
  have : IsEmpty (Fin g.size) := h ▸ Fin.isEmpty
  exact fixed_minimum _ (designated_minimum f) hx

/-- A further restriction on the current labels. -/
def refine (u : Ground g.size) : Ground n where
  size := u.size
  labels := compose g.labels u.labels
  rep i := g.rep (u.rep i)
  valid i := by simp [compose, g.valid, u.valid]

theorem refine_origin (u : Ground g.size) (i : Index u.size) :
    (g.refine u).origin i = g.origin (u.origin i) := by cases i <;> rfl

theorem refine_retains (u : Ground g.size) {X : Finset (Fin n)}
    (hx : Retains g.labels X) (hu : Retains u.labels (g.project X)) :
    Retains (g.refine u).labels X := by
  obtain ⟨T, ht⟩ := hu
  refine ⟨T, ?_⟩
  change expand (compose g.labels u.labels) T = X
  rw [expand_compose, ht, g.retained hx]

structure Move (g : Ground n) where
  remove : Fin g.size
  survivor : Bool ⊕ Rest remove

namespace Move
variable {g} (m : Move g)

def first : Index g.size := .inr m.remove
def second : Index g.size := Sum.map id Subtype.val m.survivor

theorem distinct : m.first ≠ m.second := by
  cases m with
  | mk i v =>
    cases v with
    | inl b => simp [first, second]
    | inr j => simp [first, second, Ne.symm j.property]

def agrees (X : Finset (Fin n)) :=
  bit X (g.origin m.first) = bit X (g.origin m.second)

theorem agree_iff (X : Finset (Fin n)) : m.agrees X ↔ Check m.remove m.survivor (g.project X) := by
  rw [agrees, ← g.project_bit, ← g.project_bit, Bool.eq_iff_iff]
  cases m with
  | mk i v =>
    cases v <;> simp [first, second, bit, check_pin, check_merge]

def numbering := Fintype.equivFin (Rest m.remove)

def next : Ground n where
  size := Fintype.card (Rest m.remove)
  labels := compose (compose g.labels (drop m.remove m.survivor)) (pad m.numbering.toEmbedding)
  rep i := g.rep (m.numbering.symm i).val
  valid i := by
    simp only [compose, Function.comp_apply, g.valid, Sum.elim_inr]
    rw [drop, dite_eq_right (m.numbering.symm i).property]
    simp [pad]

theorem next_size : m.next.size + 1 = g.size := by
  simpa only [next, Fintype.card_fin] using fewer m.remove

theorem smaller : m.next.size < g.size := Nat.lt_of_succ_le m.next_size.le

theorem keep {X : Finset (Fin n)} (hx : Retains g.labels X) (h : m.agrees X) :
    Retains m.next.labels X := by
  refine ⟨(forget m.remove (g.project X)).map m.numbering.toEmbedding, ?_⟩
  change expand (compose (compose g.labels (drop m.remove m.survivor))
      (pad m.numbering.toEmbedding)) ((forget m.remove (g.project X)).map m.numbering.toEmbedding) = X
  rw [expand_compose, expand_pad]
  exact checked (g.retained hx) ((m.agree_iff X).mp h)

end Move

/-- No two live representatives, including the fixed bits, are closer
than the threshold. -/
def Separated (d : Index n → Index n → ℝ) (r : ℝ) :=
  ∀ i j : Index g.size, i ≠ j → r ≤ d (g.origin i) (g.origin j)

theorem separate_or_move (d : Index n → Index n → ℝ) (r : ℝ)
    (hs : ∀ x y, d x y = d y x)
    (hf : ∀ b c, b ≠ c → r ≤ d (.inl b) (.inl c)) :
    g.Separated d r ∨ ∃ m : Move g, d (g.origin m.first) (g.origin m.second) < r := by
  by_cases h : g.Separated d r
  · exact Or.inl h
  unfold Separated at h
  push Not at h
  obtain ⟨i, j, hne, hl⟩ := h
  right
  rcases i with b | i <;> rcases j with c | j
  · exact False.elim (hl.not_ge (hf b c (fun h => hne (congrArg Sum.inl h))))
  · exact ⟨⟨j, .inl b⟩, (hs _ _).trans_lt hl⟩
  · exact ⟨⟨i, .inl c⟩, hl⟩
  · exact ⟨⟨i, .inr ⟨j, fun h => hne (congrArg Sum.inr h.symm)⟩⟩, hl⟩

end Ground
end
end SFM.RestrictionAudit
