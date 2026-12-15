module

public import SFM.RestrictionAuditDecision

/-!
# Original labels through a sequence of identifications

Dropped representatives never reappear. Equality in the quotient persists
after each later step. If a vertex cover meets every coincident pair, the
number of identifications is bounded by the size of that cover.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Ground

open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (g : Ground n)

/-- Current label of an original coordinate, possibly a fixed bit. -/
def classify : Index n → Index g.size := Sum.elim Sum.inl g.labels

@[simp] theorem classify_origin (i : Index g.size) : g.classify (g.origin i) = i := by
  cases i <;> simp [classify, origin, g.valid]

def leader (i : Index n) := g.origin (g.classify i)

theorem leader_eq_iff {i j : Index n} : g.leader i = g.leader j ↔ g.classify i = g.classify j :=
  g.origin_injective.eq_iff

@[simp] theorem leader_origin (i : Index g.size) : g.leader (g.origin i) = g.origin i := by
  simp [leader]

theorem bit_classify {X : Finset (Fin n)} (h : Retains g.labels X) (i : Index n) :
    bit X i = bit (g.project X) (g.classify i) := by
  obtain ⟨S, rfl⟩ := h
  rw [project_expand]
  rcases i with b | i
  · rfl
  · apply Bool.eq_iff_iff.mpr
    simp only [classify, Sum.elim_inr, bit, decide_eq_true_eq, mem_expand]
    cases g.labels i <;> simp [selected]

theorem bit_leader {X : Finset (Fin n)} (h : Retains g.labels X) (i : Index n) :
    bit X i = bit X (g.leader i) :=
  (g.bit_classify h i).trans (g.project_bit X _)

theorem count {A : Finset (Index n)}
    (h : ∀ i j, i ≠ j → g.leader i = g.leader j → i ∈ A ∨ j ∈ A) :
    n ≤ g.size + A.card := by
  have hinj : Set.InjOn g.classify (↑Aᶜ : Set (Index n)) := by
    intro i hi j hj he
    by_contra hn
    rcases h i j hn (g.leader_eq_iff.mpr he) with h₁ | h₂
    · exact (mem_compl.mp hi) h₁
    · exact (mem_compl.mp hj) h₂
  have hc := card_le_univ (Aᶜ.image g.classify)
  rw [card_image_of_injOn hinj, card_compl] at hc
  simp only [Index, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at hc
  omega

namespace Move
variable {g} (m : Move g)

def edge : Index n × Index n := (g.origin m.first, g.origin m.second)

theorem edge_distinct : m.edge.1 ≠ m.edge.2 :=
  fun he => m.distinct (g.origin_injective he)

def collapse : Index g.size → Index m.next.size :=
  Sum.elim Sum.inl (compose (drop m.remove m.survivor) (pad m.numbering.toEmbedding))

theorem collapsed (i : Index n) :
    m.next.classify i = m.collapse (g.classify i) := by
  rcases i with b | i
  · rfl
  · change compose (compose g.labels (drop m.remove m.survivor))
        (pad m.numbering.toEmbedding) i = m.collapse (g.labels i)
    simp only [compose, Function.comp_apply]
    cases g.labels i <;> rfl

theorem persistent {i j : Index n} (h : g.leader i = g.leader j) :
    m.next.leader i = m.next.leader j := by
  rw [leader_eq_iff, collapsed, collapsed, g.leader_eq_iff.mp h]

theorem identified : m.next.leader m.edge.1 = m.next.leader m.edge.2 := by
  rw [leader_eq_iff, collapsed, collapsed]
  simp only [edge, classify_origin]
  change Sum.elim Sum.inl (pad m.numbering.toEmbedding) (drop m.remove m.survivor m.remove) =
    m.collapse (Sum.map id Subtype.val m.survivor)
  rw [drop, dite_eq_left rfl]
  cases h : m.survivor with
  | inl b => rfl
  | inr j =>
    simp only [collapse, Sum.map_inr, Sum.elim_inr, compose, Function.comp_apply, h]
    rw [drop, dite_eq_right j.property]
    rfl

theorem original (i : Index m.next.size) :
    ∃ j, m.next.origin i = g.origin j ∧ j ≠ m.first := by
  rcases i with b | i
  · exact ⟨.inl b, rfl, by simp [first]⟩
  · exact ⟨.inr (m.numbering.symm i).val, rfl,
      fun he => (m.numbering.symm i).property (Sum.inr.inj he)⟩

theorem absent (i : Index m.next.size) : m.next.origin i ≠ m.edge.1 := by
  obtain ⟨j, he, hj⟩ := m.original i
  exact fun h => hj (g.origin_injective (he.symm.trans h))

end Move

end
end SFM.RestrictionAudit.Ground
