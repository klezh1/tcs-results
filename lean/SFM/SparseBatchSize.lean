module
public import SFM.SparseDesignWords
public import SFM.EpochCountsStockCost

/-!
# A finite index for all sparse trials in one design

The distribution batch may include empty rows. Their indicators
are either identically zero or covered by the same tail estimate.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InformationCost
open FiniteMenu FiniteMenu.Parameters
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (S : Sparse.Subdivision s b) {M : Global n} (hm : M.Sized)

abbrev Cell := Σ j : Entries V κ n, R.Groups j × Rows (n^2)

theorem cell_count (h : Large s n) (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16) :
    Fintype.card R.Cell ≤ n^4 := by
  have h₁ : overhead n ^ 18 ≤ n := by
    exact_mod_cast (h.cost 18 (by decide)).trans
      ((s.mono (show (1:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans R.size))
  have h₂ : Fintype.card (Rows (n^2)) ≤ n^3 := by
    rw [Fintype.card_fin]
    exact Nat.pow_lt_pow_right (show 1<n from h.two) (by decide)
  rw [Fintype.card_sigma]
  refine (sum_le_sum (s:=univ) (fun j _ =>
    show Fintype.card (R.Groups j × Rows (n^2)) ≤ (overhead n)^2 * n^3 from ?_)).trans ?_
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul (Strips.group_count (G:=H.G) (a:=slope V d)
      (ζ:=Repair.Dyadic.unit d) (d:=R.sheets.depth) j) h₂
  · rw [sum_const,card_univ,smul_eq_mul,← mul_assoc,pow_succ' n 3]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ he).trans
      ((pow_add (overhead n) 16 2).ge.trans h₁))

def oldBatch : Batch n R.Cell Ω M.letters A.ν where
  law x := (R.words P x.1 x.2.1 S hm).codes.law
  failure x u o :=
    R.missed P A x.1 x.2.1 x.2.2 b o ((R.words P x.1 x.2.1 S hm).codes.decode u) ≠ 0
  rate x o _ := by
    refine le_trans ?_ (R.word_rate P A x.1 x.2.1 x.2.2 S hm o)
    refine sum_le_sum fun u _ => ?_
    split <;> exact le_rfl

def decodedOld (a : R.Cell → Fin M.letters) (x : R.Cell) :=
  (R.words P x.1 x.2.1 S hm).codes.decode (a x)

theorem old_safe {a : R.Cell → Fin M.letters} {o : Ω}
    (ha : ¬ (R.oldBatch P A S hm).bad a o) (x : R.Cell) :
    R.missed P A x.1 x.2.1 x.2.2 b o (R.decodedOld P S hm a x) = 0 :=
  not_ne_iff.mp ((R.oldBatch P A S hm).safe ha x)

end
end SFM.LiveProgress.Reset.Design

