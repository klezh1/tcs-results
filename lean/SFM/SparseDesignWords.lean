module
public import SFM.SparseDesignFunding
public import SFM.SparseStoredTail
public import SFM.FiniteMenuStored
public import SFM.FiniteMenuBatch
public import SFM.FiniteMenuSparseControl

/-!
# Stored public words for a sparse row

The word law depends only on the discretized geometry. The failure
indicator refers to the original maximizing base of the enlarged row,
which is determined before the fresh support masks are purchased.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths
open FiniteMenu FiniteMenu.Parameters
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
  (S : Sparse.Subdivision s b) {M : Global n} (hm : M.Sized)

abbrev Word := Fin (repeats n) → Fin (R.phaseCount j i)

include P hm in
theorem count_bound : R.phaseCount j i ≤ M.bound := by
  have hn := SceneScale.large R.size
  exact (R.phase_bound P j i).trans ((Nat.mul_le_mul_right _ (by omega : 8 ≤ n)).trans
    ((pow_succ' n 5).ge.trans (hm.finite_power (by decide) (by omega))))

include P hm in
theorem words_bound : R.phaseCount j i ^ repeats n ≤ M.letters := by
  have hp : 0 < M.bound := pow_pos ((by have := SceneScale.large R.size; omega) : 0<n) 64
    |>.trans_le hm.big
  simpa only [one_mul,Global.letters] using primary_letters (n:=n) (show 1 ≤ M.bound from hp)
    (R.count_bound P j i hm)

def words : PublicDraw (R.Word j i) M.letters :=
  Sparse.Stored.words (R.board P j i S).stored.phases (R.words_bound P j i hm)

def localBase (o : Ω) :=
  greedyBase P.layout.A (R.height j i) i.2 w P.layout.q P.layout.order (A.V o).f

def missed (b : ℕ) (o : Ω) (old : R.Word j i) :=
  Sparse.Stored.missing
    (Sparse.Board.storedBill s (R.height j i) i.2 w P.layout.q
      (oracle A o) (R.localBase P A j i w o) (R.both P) (24*n^2*b)
      (Sparse.origin (n^2) (R.height j i)) (meshSize d / b) (R.height j i / b))
    (rowWidth (R.height j i) i.2 w P.layout.q (oracle A o) (R.both P)) old

theorem word_rate (o : Ω) :
    ∑ l, (R.words P j i S hm).codes.law.p l *
      (if R.missed P A j i w b o ((R.words P j i S hm).codes.decode l) ≠ 0
        then (1:ℝ) else 0) ≤ error n := by
  have hn : 0 < n := by have := SceneScale.large R.size; omega
  let T := Sparse.reference P.layout (le_refl _)
  have ht := (R.board P j i S).stored.stored_tail s (oracle_submodular A o)
    (greedy_base P.layout.A T.disjoint (R.height j i) i.2 w P.layout.q T.all T.nodup
      (A.V o).submodular)
    (greedy_optimal P.layout.A (R.height j i) i.2 w P.layout.q T.all T.sorted _) (repeats n)
  exact (Sparse.Stored.words_rate (R.board P j i S).stored.phases
    (R.words_bound P j i hm) _ _ ht).trans (tail hn)

end
end SFM.LiveProgress.Reset.Design

