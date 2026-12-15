module
public import SFM.SparsePatchMarks
public import SFM.SparseCutsTransfer

/-!
# Covering every fine trial by marked and stored comparisons

The stored comparisons depend only on the stored phase. Different
ticket choices in the same trial family need a single shared list.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InternalPrice
open FiniteMenu FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n)
  (x : R.Samples P Y) (old : R.Phases)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
  (a z : Fin (repeats n))

variable (hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3))

omit [DecidableEq V] in
private theorem mapped_cover {A B : Type 1} {c d e : List A} (f : A → B) (h : c ⊆ d ++ e) :
    c.map f ⊆ d.map f ++ e.map f := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact List.mem_append.mpr ((List.mem_append.mp (h hi)).imp
    List.mem_map_of_mem List.mem_map_of_mem)

theorem patch_cover_fine :
    (R.trialJob P Y S hc hs x old j i w a z).T.acts ⊆
    R.patchActs P Y S hc hs x old j i w a z (R.rowMarks P Y S hc hs x old j i w a z) ++
      R.commonActs P Y S hc hs x old j i w a z hr := by
  by_cases hv : Nonempty (Region (R.height j i) i.2 w P.layout.q)
  · let v := Classical.choice hv
    rw [R.patchActs_eq P Y S hc hs x old j i w a z _ v,
      R.commonActs_eq P Y S hc hs x old j i w a z hr v,trialJob,
      (Y j).ordinal_acts i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
        (x j i w a).1 (x j i w a).2 (old j i w z) v]
    exact mapped_cover (fun I => ((R.rowPort P hs j i w v).push I).anchor) ((Y j).row_cover i w (R.prepared P j i S hc)
      (Sparse.reference P.layout hs) (x j i w a).1 (x j i w a).2 (old j i w z)
      (R.fresh_zero P j) hr)
  · rw [trialJob,(Y j).program_empty i w (R.prepared P j i S hc)
      (Sparse.reference P.layout hs) (x j i w a).1 (x j i w a).2 (old j i w z) hv]
    exact List.nil_subset _

theorem commonRow_eq (x' : R.Samples P Y) (a' : Fin (repeats n)) :
    R.commonRow P Y S hc hs x old j i w a z hr =
    R.commonRow P Y S hc hs x' old j i w a' z hr := by
  apply Sparse.Canon.ext
  · rfl
  · funext u r
    rcases u with u|u
    · rfl
    · rfl
  · rfl
  · rfl
  · rfl

theorem commonActs_same (x' : R.Samples P Y) (a' : Fin (repeats n)) :
    R.commonActs P Y S hc hs x old j i w a z hr =
    R.commonActs P Y S hc hs x' old j i w a' z hr := by
  unfold commonActs
  split
  · rw [R.commonRow_eq P Y S hc hs x old j i w a z hr x' a']
  · rfl

end
end SFM.LiveProgress.Reset.Design
