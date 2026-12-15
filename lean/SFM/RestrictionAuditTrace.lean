module

public import SFM.RestrictionAuditQuotient

/-!
# A path of actual identifications

The finite index set records the public slots used along one history.
Each new slot identifies a current pair of representatives. The history
itself certifies that distinct slots remove distinct representatives and
that all recorded equalities hold in the final label map.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Ground

open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {J L : Type*}

/-- An original coordinate outside the epoch stays in a class of its own. -/
def ambient (g : Ground n) (e : Index n ↪ L) (l : L) : L :=
  if h : ∃ i, e i = l then e (g.leader h.choose) else l

theorem ambient_in (g : Ground n) (e : Index n ↪ L) (i : Index n) :
    g.ambient e (e i) = e (g.leader i) := by
  have h : ∃ j, e j = e i := ⟨i, rfl⟩
  rw [ambient, dite_eq_left h, e.injective h.choose_spec]

theorem ambient_out (g : Ground n) (e : Index n ↪ L) {l : L} (h : ¬ ∃ i, e i = l) :
    g.ambient e l = l := dite_eq_right h

theorem ambient_covered (g : Ground n) (e : Index n ↪ L) (A : Finset L)
    (h : ∀ i j, i ≠ j → g.leader i = g.leader j → e i ∈ A ∨ e j ∈ A) :
    ∀ i j, i ≠ j → g.ambient e i = g.ambient e j → i ∈ A ∨ j ∈ A := by
  intro i j hn he
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a,rfl⟩ := hi
    rw [ambient_in] at he
    obtain ⟨b, rfl⟩ : ∃ b, e b = j := by
      by_contra hh
      rw [ambient_out _ _ hh] at he
      exact hh ⟨_, he⟩
    rw [ambient_in] at he
    exact h a b (fun hab => hn (congrArg e hab)) (e.injective he)
  · rw [ambient_out _ _ hi] at he
    by_cases hj : ∃ b, e b = j
    · obtain ⟨b,rfl⟩ := hj
      rw [ambient_in] at he
      exact False.elim (hi ⟨_,he.symm⟩)
    · rw [ambient_out _ _ hj] at he
      exact False.elim (hn he)

inductive Trace (edge : J → Index n × Index n) : Ground n → Finset J → Prop where
  | empty : Trace edge (start n) ∅
  | add {g : Ground n} {I : Finset J} (t : Trace edge g I)
      (m : Move g) (j : J) (h : edge j = m.edge) : Trace edge m.next (insert j I)

namespace Trace

variable {edge : J → Index n × Index n} {g : Ground n} {I : Finset J}

theorem absent (t : Trace edge g I) (j : J) (hj : j ∈ I) (i : Index g.size) :
    g.origin i ≠ (edge j).1 := by
  induction t with
  | empty => simp at hj
  | add t m k hk ih =>
    rcases mem_insert.mp hj with rfl | hj
    · rw [hk]
      exact m.absent i
    · obtain ⟨l, hl, _⟩ := m.original i
      rw [hl]
      exact ih hj l

theorem removed (t : Trace edge g I) (m : Move g) (j : J) (h : edge j = m.edge) : j ∉ I :=
  fun hj => t.absent j hj m.first (by rw [h]; rfl)

theorem size (t : Trace edge g I) : I.card + g.size = n := by
  induction t with
  | empty => simp [start]
  | add t m k hk ih =>
    rw [card_insert_of_notMem (t.removed m k hk)]
    have := m.next_size
    omega

theorem identified (t : Trace edge g I) (j : J) (hj : j ∈ I) :
    g.leader (edge j).1 = g.leader (edge j).2 := by
  induction t with
  | empty => simp at hj
  | add t m k hk ih =>
    rcases mem_insert.mp hj with rfl | hj
    · rw [hk]
      exact m.identified
    · exact m.persistent (ih hj)

theorem fresh (t : Trace edge g I) : Set.InjOn (fun j => (edge j).1) ↑I := by
  induction t with
  | empty => simp
  | add t m k hk ih =>
    intro i hi j hj he
    change (edge i).1 = (edge j).1 at he
    rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
    · rfl
    · rw [hk] at he
      exact False.elim (t.absent j hj' m.first he)
    · rw [hk] at he
      exact False.elim (t.absent i hi' m.first he.symm)
    · exact ih hi' hj' he

theorem lifted_fresh (t : Trace edge g I) (e : Index n ↪ L) :
    Set.InjOn (fun j => e (edge j).1) ↑I :=
  fun _ hi _ hj h => t.fresh hi hj (e.injective h)

theorem lifted_identified (t : Trace edge g I) (e : Index n ↪ L) (j : J) (hj : j ∈ I) :
    g.ambient e (e (edge j).1) = g.ambient e (e (edge j).2) := by
  rw [ambient_in, ambient_in, t.identified j hj]

end Trace

end
end SFM.RestrictionAudit.Ground
