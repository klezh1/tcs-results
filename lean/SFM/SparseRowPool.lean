module
public import SFM.EpochCountsBallot

/-! # Candidate anchors for a single sparse row -/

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

def rowPool := Install.pool fun az : Fin (repeats n) × Fin (repeats n) =>
  (R.trialJob P Y S hc hs x old j i w az.1 az.2).T.acts

theorem rowPool_mem (a z : Fin (repeats n)) :
    (R.trialJob P Y S hc hs x old j i w a z).T.acts ⊆ R.rowPool P Y S hc hs x old j i w := by
  intro I hi
  exact (Install.member I).mpr ⟨(a,z),hi⟩

theorem rowPool_sub : R.rowPool P Y S hc hs x old j i w ⊆ R.trialPool P Y S hc hs x old := by
  intro I hi
  obtain ⟨⟨a,z⟩,ha⟩ := (Install.member I).mp hi
  exact R.contains P Y S hc hs x old j i w a z ha

end
end SFM.LiveProgress.Reset.Design
