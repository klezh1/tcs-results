module
public import SFM.SparseScene

/-!
# The ordered local list and its actual physical table

We retain the given ordering inside every tie, then pass from its
global labels to the subtype of the enlargement. The precharge in
the physical table is exactly the union of atoms above the window.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset BaseField Widths Interleave PriceTransport Competitor
noncomputable section

variable {α V : Type} {R : ℝ} {q : α → ℝ} {M : ℕ} {p : Fin 2} {w : Rows M}

def selected (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ) (L : List α) :=
  L.filter (fun i => decide (Windows.inside R (number p w) (q i)))

def sequence (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ)
    (L : List α) : List (Region R p w q) :=
  (selected R p w q L).attach.map fun i =>
    ⟨i.val,by
      have hi := i.property
      unfold selected at hi
      exact of_decide_eq_true (List.mem_filter.mp hi).2⟩

theorem sequence_map (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ) (L : List α) :
    (sequence R p w q L).map (labels R p w q) = selected R p w q L := by
  rw [sequence,List.map_map]
  exact List.attach_map_subtype_val _

variable {L : List α}

theorem sequence_nodup (h : L.Nodup) : (sequence R p w q L).Nodup := by
  apply List.Nodup.of_map (labels R p w q)
  rw [sequence_map]
  exact h.filter _

theorem sequence_sorted (h : L.Pairwise fun i j => q j ≤ q i) :
    (sequence R p w q L).Pairwise fun i j => q j.val ≤ q i.val := by
  have hh : (selected R p w q L).Pairwise fun i j => q j ≤ q i := h.filter _
  rw [← sequence_map,List.pairwise_map] at hh
  exact hh

theorem sequence_length (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ) (L : List α) :
    (sequence R p w q L).length ≤ L.length := by
  rw [← List.length_map (f := labels R p w q),sequence_map]
  exact List.length_filter_le _ _

theorem sequence_all (h : ∀ i, i ∈ L) (x : Region R p w q) :
    x ∈ sequence R p w q L := by
  have hi : labels R p w q x ∈ selected R p w q L :=
    List.mem_filter.mpr ⟨h _,decide_eq_true x.property⟩
  rw [← sequence_map,List.mem_map] at hi
  obtain ⟨y,hy,he⟩ := hi
  rwa [← (labels R p w q).injective he]

variable [Fintype α] [DecidableEq α] [DecidableEq V]
  (A : α → Finset V)

def priorAtoms (A : α → Finset V) (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ) :=
  (before R p w q).biUnion A

omit [DecidableEq α] in
theorem priorAtoms_disjoint (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (l : List (Region R p w q)) :
    Disjoint (priorAtoms A R p w q) (cover (A ∘ labels R p w q) l) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,hx'⟩ := (Slab.mem_cover_iff _ _ _).mp hx'
  have he : i ≠ labels R p w q j := by
    intro h
    subst i
    exact j.property.2.not_ge ((mem_upperSet _ _ _).mp hi)
  exact disjoint_left.mp (hA _ _ he) hx hx'

omit [Fintype α] in
theorem expand_sequence (h : ∀ i, i ∈ L) (S : Finset (Region R p w q)) :
    expand (A ∘ labels R p w q) (sequence R p w q L) id S =
      (S.map (labels R p w q)).biUnion A := by
  ext x
  rw [expand_mem,mem_biUnion]
  constructor
  · rintro ⟨i,_,hi,hx⟩
    exact ⟨_,mem_map.mpr ⟨i,hi,rfl⟩,hx⟩
  · rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact ⟨j,sequence_all h j,hj,hx⟩

theorem quotient_sequence (h : ∀ i, i ∈ L) (f : Finset V → ℝ) :
    quotient (A ∘ labels R p w q) (priorAtoms A R p w q) (sequence R p w q L) id f =
      restricted R p w q (Competitor.table A f) := by
  ext S
  rw [quotient,expand_sequence _ h,restricted,SignBase.minor,Competitor.table,
    Competitor.table,union_biUnion]
  rfl

end
end SFM.Sparse.Parity
