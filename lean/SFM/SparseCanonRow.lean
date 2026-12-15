module
public import SFM.SparseCanon
public import SFM.SparseSceneLift
public import SFM.RepairPortWindow

/-!
# The local data supplied by an enlarged sparse row

The actual payment metric is one witness for the purely local
admissibility conditions. Its value plays no part in choosing a design.
-/

@[expose] public section
namespace SFM.Sparse.Board.Prepared
open Finset BaseField BaseField.Slots Parity Repair
open scoped Classical
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}
  (B : Prepared s n m N a δ u R C D q y z)
  (hall : ∀ i, i ∈ L) (hnd : L.Nodup) (hs : L.Pairwise fun i j => q j ≤ q i)
  (hl : L.length ≤ n) (p : Fin 2) (w : Rows M) (j k : Fin m)
  (F G : Finset (Region R p w q))

omit [DecidableEq α] [Fintype Y] [Fintype Z] in
include B in
theorem canon_valid (L : List α) :
    let r := (selected R p w q L).get
    NaturalMetric.Valid C (fun t => fields s R N a δ u j k q y z t ∘ r)
      (fun t => z t ∘ r) (fun i l => D (r i) (r l)) := by
  intro r
  refine ⟨⟨fun i => B.payment.metric.self (r i),
    fun i l => B.payment.metric.symm (r i) (r l),
    fun i l v => B.payment.metric.triangle (r i) (r l) (r v)⟩,
    fun i l => B.payment.bounded B.setup.positions (r i) (r l),?_,
    fun i l => B.payment.separates (r i) (r l)⟩
  exact fun i l => B.setup.separates (B.pad _) B.payment.metric.self B.payment.one
    B.payment.separates B.payment.coarse B.ratio j k (r i) (r l)

def canon : Canon s (Fields α Y Z) Z n N (selected R p w q L).length
    a (midpoint a δ u) u R C := by
  let r := (selected R p w q L).get
  let e := Port.windowEquiv R (number p w) q L hall hnd
  have hr : Function.Injective r := List.nodup_iff_injective_get.mp (hnd.filter _)
  refine ⟨q ∘ r,fun t => fields s R N a δ u j k q y z t ∘ r,
    fun t => z t ∘ r,univ.filter fun i => e i ∈ F,univ.filter fun i => e i ∈ G,
    ⟨fun i l => D (r i) (r l),B.canon_valid p w j k L,
      fun i l => B.payment.lip _ _,fun i l h => B.payment.distinct _ _ (hr.ne h)⟩,
    (B.setup.tracks s R j k).pullback r,?_,
    fun i l => row_span (B.setup.fresh.positive.trans_le B.pitch) (e i) (e l),
    B.payment.size,(List.length_filter_le _ _).trans hl,B.payment.one,B.payment.small,
    B.pitch,B.height⟩
  have h : (selected R p w q L).Pairwise fun i l => q l ≤ q i := hs.filter _
  rw [← List.map_get_finRange (selected R p w q L),List.pairwise_map] at h
  exact h

omit [DecidableEq α] [Fintype Y] [Fintype Z] in
theorem canon_dominates (i t : Fin (selected R p w q L).length) :
    D ((selected R p w q L).get i) ((selected R p w q L).get t) ≤
      (B.canon hall hnd hs hl p w j k F G).D i t :=
  (B.canon_valid p w j k L).le i t

end
end SFM.Sparse.Board.Prepared
