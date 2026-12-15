module
public import SFM.SparseWindowList

/-!
# Consecutive blocks of the original order

Each enlarged window inherits the actual order on ties. The different
windows of a family are disjoint and have strictly ordered intervals;
labels in the gaps stay fixed.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset BaseField Widths Interleave
noncomputable section

variable {α V : Type} {R : ℝ} {q : α → ℝ} {M : ℕ} {p : Fin 2} {w : Rows M}
  {L : List α}

theorem split_at (t : ℝ) (hs : L.Pairwise fun i j => q j ≤ q i) :
    L = L.filter (fun i => decide (t ≤ q i)) ++ L.filter (fun i => decide (q i < t)) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp hs
    rcases le_or_gt t (q i) with hi|hi
    · rw [List.filter_cons_of_pos (by simp [hi]),
        List.filter_cons_of_neg (by simp [hi.not_gt]),List.cons_append]
      exact congrArg (List.cons i) (ih hs)
    · have hz : L.filter (fun i => decide (t ≤ q i)) = [] :=
        List.filter_eq_nil_iff.mpr (fun j hj => by simp [(lt_of_le_of_lt (h j hj) hi).not_ge])
      rw [List.filter_cons_of_neg (by simp [hi.not_ge]),
        List.filter_cons_of_pos (by simp [hi]),hz,List.nil_append]
      simpa only [hz,List.nil_append] using congrArg (List.cons i) (ih hs)

def firstBlock (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ) (L : List α) :=
  L.filter (fun i => decide (hi R p w + R/4 ≤ q i))

def finalBlock (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ) (L : List α) :=
  L.filter (fun i => decide (q i < lo R p w - R/4))

theorem split (hR : 0 < R) (p : Fin 2) (w : Rows M)
    (hs : L.Pairwise fun i j => q j ≤ q i) :
    L = firstBlock R p w q L ++ (selected R p w q L ++ finalBlock R p w q L) := by
  have hh : lo R p w - R/4 ≤ hi R p w + R/4 := by linarith only [width R p w,hR]
  let d (i : α) := decide (q i < hi R p w + R/4)
  refine (split_at (hi R p w + R/4) hs).trans (congrArg (firstBlock R p w q L ++ ·) ?_)
  refine (split_at (lo R p w - R/4) (hs.filter d)).trans ?_
  apply congrArg₂ List.append
  · rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    simp [d,Windows.inside,start,stop_eq,Bool.and_comm]
  · rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases he : q i < lo R p w - R/4
    · simp [d,he,he.trans_le hh]
    · simp [he]

theorem isolated (hR : 0 < R) (p : Fin 2) {w v : Rows M}
    {x : α} (hx : x ∈ selected R p w q L) (hy : x ∈ selected R p v q L) : w = v :=
  (isParity M p).inj (Windows.unique_index hR ((isParity M p).fixed w v)
    (of_decide_eq_true (List.mem_filter.mp hx).2)
    (of_decide_eq_true (List.mem_filter.mp hy).2))

theorem earlier (hR : 0 < R) (p : Fin 2) {w v : Rows M}
    (h : w < v) {x : α} (hx : x ∈ selected R p v q L) : x ∈ firstBlock R p w q L := by
  unfold selected at hx
  have hm := of_decide_eq_true (List.mem_filter.mp hx).2
  rw [Windows.inside,start,stop_eq] at hm
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1,decide_eq_true
    ((separated hR p h).trans hm.1)⟩

variable [Fintype α] [DecidableEq α] [DecidableEq V]

omit [DecidableEq α] in
theorem first_cover (A : α → Finset V) (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ)
    (h : ∀ x, x ∈ L) :
    cover A (firstBlock R p w q L) = priorAtoms A R p w q := by
  ext x
  simp only [Slab.mem_cover_iff,firstBlock,List.mem_filter,h,true_and,decide_eq_true_eq,
    priorAtoms,mem_biUnion,before,Windows.preceding,mem_upperSet,stop_eq]

omit [Fintype α] [DecidableEq α] in
theorem occupied_region {D : Finset α} (h : w ∈ occupied D q R M p) :
    Nonempty (Region R p w q) := by
  obtain ⟨i,hi⟩ := (mem_filter.mp h).2
  exact ⟨⟨i,by rw [Windows.inside,start,stop_eq];exact (mem_filter.mp hi).2⟩⟩

end
end SFM.Sparse.Parity
