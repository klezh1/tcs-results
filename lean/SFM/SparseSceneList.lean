module
public import SFM.SparseWindowList

/-!
# A sorted physical segment for every choice of shifts

Neither its ordering, its greedy base, nor its precharge depends on
the selected strip or the two shifts. This fixes the maximizing base
before any of the averaging arguments.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Parity PriceTransport PriceTransport.Pass Widths
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}

namespace Parity

def greedyBase (A : α → Finset V) (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ)
    (L : List α) (f : Finset V → ℝ) : Region R p w q → ℝ :=
  coordinate (A ∘ labels R p w q) (priorAtoms A R p w q) id f (sequence R p w q L)

theorem greedy_optimal (A : α → Finset V) (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ)
    (h : ∀ i, i ∈ L) (hs : L.Pairwise fun i j => q j ≤ q i) (f : Finset V → ℝ) :
    lovasz (restricted R p w q (Competitor.table A f)) (q ∘ labels R p w q) =
      ∑ x, (q ∘ labels R p w q) x * greedyBase A R p w q L f x := by
  rw [← quotient_sequence A h]
  exact scan_support _ id f _ (sequence_sorted hs)

theorem greedy_base (A : α → Finset V) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ) (h : ∀ i, i ∈ L) (hn : L.Nodup)
    {f : Finset V → ℝ} (hf : IsSubmodular f) :
    IsBase (restricted R p w q (Competitor.table A f)) (greedyBase A R p w q L f) := by
  rw [← quotient_sequence A h]
  exact scan_base _ id hf _ (nodup_cover _ (fun _ _ hne =>
    hA _ _ (fun he => hne ((labels R p w q).injective he))) (sequence_nodup hn))

end Parity

namespace Board.Prepared
variable (B : Prepared s n m N a δ u R C D q y z)
  (A : α → Finset V) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
  (p : Fin 2) (w : Rows M) (j k : Fin m) (F G : Finset (Region R p w q))

theorem segment (hn : L.Nodup) (hl : L.length ≤ n) :
    (B.scene A hA p w j k F G).Segment (priorAtoms A R p w q) (Parity.sequence R p w q L) :=
  ⟨sequence_nodup hn,priorAtoms_disjoint _ hA _,(sequence_length _ _ _ _ _).trans hl,
    fun _ _ _ _ h => B.payment.distinct _ _ (fun he => h (Subtype.ext he))⟩

theorem ordered (hs : L.Pairwise fun i j => q j ≤ q i) :
    (B.scene A hA p w j k F G).Ordered (Parity.sequence R p w q L) :=
  sequence_sorted hs

theorem table (h : ∀ i, i ∈ L) (f : Finset V → ℝ) :
    (B.scene A hA p w j k F G).localTable f (priorAtoms A R p w q) (Parity.sequence R p w q L) =
      restricted R p w q (Competitor.table A f) :=
  quotient_sequence A h f

theorem witness_cost (h : ∀ i, i ∈ L) (f : Finset V → ℝ) :
    (B.witness A hA p w j k F G).J f (priorAtoms A R p w q) (Parity.sequence R p w q L) =
      rowWidth R p w q (Competitor.table A f) z := by
  rw [Scene.Witness.J,B.table A hA p w j k F G h]
  rfl

theorem residual (h : ∀ i, i ∈ L) (f : Finset V → ℝ) :
    (B.scene A hA p w j k F G).residual f (priorAtoms A R p w q) (Parity.sequence R p w q L) =
      weighted N (midpoint a δ u) u R (q ∘ labels R p w q)
        (fun t => fields s R N a δ u j k q y z t ∘ labels R p w q)
        F G (restricted R p w q (Competitor.table A f)) (greedyBase A R p w q L f) := by
  rw [← quotient_sequence A h]
  rfl

end Board.Prepared
end
end SFM.Sparse
