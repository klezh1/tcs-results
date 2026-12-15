module
public import SFM.SparseRowPool
public import SFM.SparseCanonMatch

/-!
# The ordinal word underlying a whole sparse ballot row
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

omit [DecidableEq V] in
private theorem pool_map {I : Type} {A B : Type 1} [Fintype I] (a : I → List A)
    (b : I → List B) (f : B → A) (h : ∀ i, a i = (b i).map f) :
    (univ : Finset I).toList.flatMap a = ((univ : Finset I).toList.flatMap b).map f := by
  rw [List.map_flatMap]
  exact congrArg (fun c => (univ : Finset I).toList.flatMap c) (funext h)

def rowWord := Install.pool fun az : Fin (repeats n) × Fin (repeats n) =>
  ((Y j).ordinal i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    (x j i w az.1).1 (x j i w az.1).2 (old j i w az.2)).design.acts

theorem rowPool_word (v : Region (R.height j i) i.2 w P.layout.q) :
    let W := Repair.Port.window P.layout.A (R.height j i) (number i.2 w) P.layout.q
      P.layout.order (Sparse.reference P.layout hs).all (Sparse.reference P.layout hs).nodup v
    R.rowPool P Y S hc hs x old j i w = (R.rowWord P Y S hc hs x old j i w).map
      (fun I => (W.push I).anchor) := by
  intro W
  exact pool_map (fun az : Fin (repeats n) × Fin (repeats n) =>
      (R.trialJob P Y S hc hs x old j i w az.1 az.2).T.acts)
    (fun az => ((Y j).ordinal i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
      (x j i w az.1).1 (x j i w az.1).2 (old j i w az.2)).design.acts)
    (fun I => (W.push I).anchor) (fun az => by
      exact (Y j).ordinal_acts i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
        (x j i w az.1).1 (x j i w az.1).2 (old j i w az.2) v)

theorem rowPool_empty (he : ¬Nonempty (Region (R.height j i) i.2 w P.layout.q)) :
    R.rowPool P Y S hc hs x old j i w = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro I hi
  unfold rowPool at hi
  obtain ⟨az,ha⟩ := (Install.member I).mp hi
  have hz := (Y j).program_empty i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    (x j i w az.1).1 (x j i w az.1).2 (old j i w az.2) he
  exact List.not_mem_nil (hz ▸ ha)

end
end SFM.LiveProgress.Reset.Design
