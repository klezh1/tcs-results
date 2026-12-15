module

public import SFM.EpochCountsReceipts
public import SFM.EpochCountsTotals

/-!
# Sparse pilot lists for a fixed set of public draws

A ballot specifies a field, one of its parity families and two trial
numbers. A single ballot pays for all rows, whose position counts
share the same geometric bound.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InformationCost InternalPrice
open FiniteMenu FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n)

abbrev Ballot := Σ j : Entries V κ n,
  R.Groups j × Fin (repeats n) × Fin (repeats n)

abbrev Samples := ∀ j : Entries V κ n, ∀ i : R.Groups j, ∀ w : Rows (n^2),
  Fin (repeats n) → (Y j).Ticket i w × Fin (R.phaseCount j i)

abbrev Phases := ∀ j : Entries V κ n, ∀ i : R.Groups j, Rows (n^2) →
  Fin (repeats n) → Fin (R.phaseCount j i)

theorem ballot_count (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16) :
    Fintype.card R.Ballot ≤ (InformationCost.pool n)^8 := by
  have hr := Nat.le_of_succ_le (InformationCost.Large.repeat_count n)
  rw [Fintype.card_sigma]
  refine (sum_le_sum (s:=univ) fun j _ =>
    show Fintype.card (R.Groups j × Fin (repeats n) × Fin (repeats n)) ≤
      overhead n ^ 4 from ?_).trans ?_
  · have hh : Fintype.card (Fin (repeats n) × Fin (repeats n)) ≤ overhead n * overhead n := by
      rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_le_mul hr hr
    rw [Fintype.card_prod]
    apply (Nat.mul_le_mul (Strips.group_count (G:=H.G) (a:=slope V d)
      (ζ:=Repair.Dyadic.unit d) (d:=R.sheets.depth) j) hh).trans
    rw [← sq,← pow_add]
  · rw [sum_const,card_univ,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ he).trans
    rw [← pow_add]
    exact (pool_covers _ (by decide)).trans (Nat.le_self_pow (by decide) _)

variable (x : R.Samples P Y) (old : R.Phases)

abbrev trialJob (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (a z : Fin (repeats n)) :=
  (Y j).program i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    (x j i w a).1 (x j i w a).2 (old j i w z)

abbrev jobs (c : R.Ballot) (w : Rows (n^2)) :=
  R.trialJob P Y S hc hs x old c.1 c.2.1 w c.2.2.1 c.2.2.2

def actions (c : R.Ballot) (w : Rows (n^2)) := (R.jobs P Y S hc hs x old c w).T.acts

def trialPool :=
  Install.pool (fun c => Install.pool (R.actions P Y S hc hs x old c))

theorem contains (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (a z : Fin (repeats n)) :
    (R.trialJob P Y S hc hs x old j i w a z).T.acts ⊆ R.trialPool P Y S hc hs x old := by
  intro I hi
  exact (Install.member I).mpr ⟨⟨j,i,a,z⟩,(Install.member I).mpr ⟨w,hi⟩⟩

end
end SFM.LiveProgress.Reset.Design
